import OwfCommit.Extraction.CHV.FullSpaceNode
import OwfCommit.Extraction.CHV.HistoryTrace

/-! A fixed sender space for a bounded native IH tree. A dependent product
allocates a distinct workspace to every reached-node index before any
queries. The active gate acts on sender data and its one allocated slot. -/
namespace OwfCommit.CHVGlobalPadding

open ClassicalInteraction InteractiveHashing Matrix RewindCircuit HeavyParentInstrument
open scoped Classical Kronecker
noncomputable section

open private OwfCommit.CHVHistoryTrace.left_entry OwfCommit.CHVHistoryTrace.right_entry
  from OwfCommit.Extraction.CHV.HistoryTrace

section Banks

variable {A : Type} [Fintype A] [DecidableEq A] {d : ℕ} (W : A → Type) [∀ a, Fintype (W a)]

abbrev Bank := (a : A) → W a
abbrev Space := Fin d × Bank W
abbrev Active (a : A) := Fin d × W a
abbrev Rest (a : A) := (b : {b : A // b ≠ a}) → W b.1

/-- Rearrange the fixed allocation around the queried slot. -/
def focus (a : A) : Space (d := d) W ≃ Active (d := d) W a × Rest W a :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt a W)).trans (Equiv.prodAssoc _ _ _).symm

omit [Fintype A] [∀ a, Fintype (W a)] in
@[simp] theorem focus_rest (a : A) (x : Space (d := d) W) (b : {b : A // b ≠ a}) :
    (focus W a x).2 b = x.2 b.1 := rfl

def lift (a : A) (K : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ) :
    Matrix (Space (d := d) W) (Space (d := d) W) ℂ :=
  (K ⊗ₖ (1 : Matrix (Rest W a) (Rest W a) ℂ)).submatrix (focus W a) (focus W a)

omit [∀ a, Fintype (W a)] in
theorem lift_focused (a : A) (K : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ) :
    (lift W a K).submatrix (focus W a).symm (focus W a).symm =
      K ⊗ₖ (1 : Matrix (Rest W a) (Rest W a) ℂ) := by
  ext i j : 1
  simp only [lift,Matrix.submatrix_apply,Equiv.apply_symm_apply]

theorem lift_mul (a : A) (K L : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ) :
    lift W a (K*L) = lift W a K * lift W a L := by
  rw [lift,lift,lift,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul]

omit [∀ a, Fintype (W a)] in
theorem lift_adjoint (a : A) (K : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ) :
    (lift W a K)ᴴ = lift W a Kᴴ := by
  simp only [lift,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

omit [∀ a, Fintype (W a)] in
theorem lift_one (a : A) : lift (d := d) W a 1 = 1 := by
  rw [lift,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

/-- Fix the spectator coordinates and include the whole active register. -/
def inject (a : A) (u : Rest W a) : Matrix (Space (d := d) W) (Active (d := d) W a) ℂ :=
  fun x i => if x = (focus W a).symm (i,u) then 1 else 0

theorem lift_inject (a : A) (u : Rest W a) (K : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ) :
    lift W a K * inject W a u = inject W a u * K := by
  ext x j : 1
  obtain ⟨⟨i,v⟩,rfl⟩ := (focus W a).symm.surjective x
  have localEntry (k : Active (d := d) W a) :
      lift W a K ((focus W a).symm (i,v)) ((focus W a).symm (k,u)) =
        K i k * (1 : Matrix (Rest W a) (Rest W a) ℂ) v u := by
    simp only [lift,Matrix.submatrix_apply,Equiv.apply_symm_apply,Matrix.kronecker_apply]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [inject,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    localEntry,(focus W a).symm.injective.eq_iff,Prod.mk.injEq]
  by_cases e : v = u
  · subst v
    rw [Matrix.one_apply_eq,mul_one]
    simp
  · simp [e,Matrix.one_apply_ne e]

omit [∀ a, Fintype (W a)] in
theorem lift_inactive (a b : A) (other : b ≠ a)
    (K : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ)
    {x y : Space (d := d) W} (different : x.2 b ≠ y.2 b) : lift W a K x y = 0 := by
  have h : (focus W a x).2 ≠ (focus W a y).2 := by
    intro same
    exact different (congrFun same ⟨b,other⟩)
  simp only [lift,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply_ne h,mul_zero]

abbrev Word := List (Σ a, Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ)

def run : Word (d := d) W → Matrix (Space (d := d) W) (Space (d := d) W) ℂ
  | [] => 1
  | step :: tail => run tail * lift W step.1 step.2

/-- The same inactivity holds for every chronological product choosing
only other slots. This includes products of fine-path Kraus matrices. -/
theorem run_inactive (b : A) (steps : Word (d := d) W)
    (inactive : ∀ step ∈ steps, b ≠ step.1) {x y : Space (d := d) W}
    (different : x.2 b ≠ y.2 b) : run W steps x y = 0 := by
  induction steps generalizing x y with
  | nil => rw [run,Matrix.one_apply_ne (fun h => different (congrArg (fun z : Space (d := d) W => z.2 b) h))]
  | cons step tail ih =>
    obtain ⟨a,K⟩ := step
    rw [run,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases eq : x.2 b = z.2 b
    · rw [lift_inactive W a b (inactive ⟨a,K⟩ (List.mem_cons_self ..)) K (fun h => different (eq.trans h)),mul_zero]
    · rw [ih (fun v mem => inactive v (List.mem_cons_of_mem _ mem)) eq,zero_mul]

def BlankSupported (b : A) (blank : W b) (ρ : Matrix (Space (d := d) W) (Space (d := d) W) ℂ) : Prop :=
  ∀ x y, x.2 b ≠ blank ∨ y.2 b ≠ blank → ρ x y = 0

/-- A future slot initialized to blank stays blank on the whole joint
operator, even when the other slots and data are entangled. -/
theorem run_blank (b : A) (blank : W b) (steps : Word (d := d) W)
    (inactive : ∀ step ∈ steps, b ≠ step.1) (ρ : Matrix (Space (d := d) W) (Space (d := d) W) ℂ)
    (hρ : BlankSupported W b blank ρ) : BlankSupported W b blank (run W steps * ρ * (run W steps)ᴴ) := by
  let M := run W steps
  have pinned {x y : Space (d := d) W} (off : x.2 b ≠ y.2 b) : M x y = 0 :=
    run_inactive W b steps inactive off
  have left : BlankSupported W b blank (M * ρ) := by
    intro x y off
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases eq : x.2 b = t.2 b
    · rw [hρ t y (by simpa only [← eq] using off),mul_zero]
    · rw [pinned eq,zero_mul]
  intro x y off
  change (M * ρ * Mᴴ) x y = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases eq : t.2 b = y.2 b
  · rw [left x t (by simpa only [eq] using off),zero_mul]
  · rw [Matrix.conjTranspose_apply,pinned (Ne.symm eq),star_zero,mul_zero]

omit [∀ a, Fintype (W a)] in
private theorem focused_block (a : A) (K : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ) :
    K ⊗ₖ (1 : Matrix (Rest W a) (Rest W a) ℂ) = blockDiagonal (fun _ : Rest W a => K) := by
  ext ⟨u,h⟩ ⟨v,s⟩ : 1
  simp [Matrix.one_apply,Matrix.blockDiagonal]

/-- Both spectator indices are retained, so this equality includes
off-diagonal terms between distinct spectator configurations. -/
theorem lift_cross (a : A) (K : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ)
    (ρ : Matrix (Space (d := d) W) (Space (d := d) W) ℂ) (h s : Rest W a) :
    (lift W a K * ρ * (lift W a K)ᴴ).submatrix
        (fun i => (focus W a).symm (i,h)) (fun j => (focus W a).symm (j,s)) =
      K * ρ.submatrix (fun i => (focus W a).symm (i,h)) (fun j => (focus W a).symm (j,s)) * Kᴴ := by
  let e := focus (d := d) W a
  let G := fun _ : Rest W a => K
  let σ := ρ.submatrix e.symm e.symm
  have reindexed : (lift W a K * ρ * (lift W a K)ᴴ).submatrix e.symm e.symm =
      blockDiagonal G * σ * (blockDiagonal G)ᴴ := by
    simp only [e,G,σ,← Matrix.submatrix_mul_equiv _ _ (focus W a).symm (focus W a).symm (focus W a).symm,
      ← Matrix.conjTranspose_submatrix,lift_focused,focused_block]
  ext i j : 1
  have target : (lift W a K * ρ * (lift W a K)ᴴ) (e.symm (i,h)) (e.symm (j,s)) =
      (blockDiagonal G * σ * (blockDiagonal G)ᴴ) (i,h) (j,s) := congrFun (congrFun reindexed (i,h)) (j,s)
  rw [Matrix.submatrix_apply,target,OwfCommit.CHVHistoryTrace.right_entry]
  simp_rw [OwfCommit.CHVHistoryTrace.left_entry G σ i _ h s]
  rfl

end Banks

section Tree

variable {Q : Type} {d : ℕ}
  (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)

def descend {Q : Type} (S : Q → Type) : Option (Bool × Q) → Type
  | none => Empty
  | some (_,q) => S q

/-- Enumerate all raw live row paths. Several fine paths may have the
same public transcript and control; they are still different indices. -/
def Node : (r k pos : ℕ) → Q → Type
  | 0, _, _, _ => Empty
  | r+1, k, p, q => Unit ⊕ (Σ h : Bits (k+r), Σ a : (P p (k+r) q h).Path,
      descend (Node r k (p+1)) ((P p (k+r) q h).report a))

@[instance_reducible] def nodeFintype : (r k p : ℕ) → (q : Q) → Fintype (Node P r k p q)
  | 0, _, _, _ => inferInstanceAs (Fintype Empty)
  | r+1,k,p,q => by
    letI (h : Bits (k+r)) : Fintype (P p (k+r) q h).Path := (P p (k+r) q h).pathFintype
    letI (h : Bits (k+r)) (a : (P p (k+r) q h).Path) :
        Fintype (descend (Node P r k (p+1)) ((P p (k+r) q h).report a)) := by
      cases (P p (k+r) q h).report a with
      | none => exact inferInstanceAs (Fintype Empty)
      | some x => exact nodeFintype r k (p+1) x.2
    exact inferInstanceAs (Fintype (Unit ⊕ (Σ h : Bits (k+r), Σ a : (P p (k+r) q h).Path,
      descend (Node P r k (p+1)) ((P p (k+r) q h).report a))))

attribute [local instance] nodeFintype

structure Site (Q : Type) where
  pos : ℕ
  width : ℕ
  coord : Q

private def childLocation {S : Q → Type} (next : ∀ q, S q → Site Q) :
    (o : Option (Bool × Q)) → descend S o → Site Q
  | none, t => t.elim
  | some (_,q), t => next q t

def location : (r k p : ℕ) → (q : Q) → Node P r k p q → Site Q
  | 0, _, _, _, n => nomatch n
  | r+1,k,p,q,.inl _ => ⟨p,k+r,q⟩
  | r+1,k,p,q,.inr ⟨h,a,t⟩ =>
    childLocation (location r k (p+1)) ((P p (k+r) q h).report a) t

@[simp] theorem root_location (r k p : ℕ) (q : Q) :
    location P (r+1) k p q (.inl ()) = ⟨p,k+r,q⟩ := rfl

def nodeRows {r k p : ℕ} {q : Q} (n : Node P r k p q) :=
  let z := location P r k p q n
  P z.pos z.width z.coord

theorem location_bounds : ∀ (r k p : ℕ) (q : Q) (n : Node P r k p q),
    p ≤ (location P r k p q n).pos ∧ (location P r k p q n).pos < p+r
  | 0, _, _, _, n => nomatch n
  | r+1,k,p,q,.inl ⟨⟩ => by
    change p ≤ p ∧ p < p+(r+1)
    omega
  | r+1,k,p,q,.inr ⟨h,a,t⟩ => by
    have bound (o : Option (Bool × Q)) (u : descend (Node P r k (p+1)) o) :
        p ≤ (childLocation (location P r k (p+1)) o u).pos ∧
          (childLocation (location P r k (p+1)) o u).pos < p+(r+1) := by
      rcases o with _ | ⟨_,q'⟩
      · exact u.elim
      · simp only [childLocation]
        have here := location_bounds r k (p+1) q' u
        omega
    exact bound ((P p (k+r) q h).report a) t

def depth {r k p : ℕ} {q : Q} (n : Node P r k p q) : Fin r :=
  ⟨(location P r k p q n).pos-p,by have h := location_bounds P r k p q n; omega⟩

def child (r k p : ℕ) (q : Q) (h : Bits (k+r)) (a : (P p (k+r) q h).Path) {b : Bool} {q' : Q}
    (ok : (P p (k+r) q h).report a = some (b,q')) (n : Node P r k (p+1) q') :
    Node P (r+1) k p q :=
  .inr ⟨h,a,cast (congrArg (descend (Node P r k (p+1))) ok.symm) n⟩

theorem child_injective (r k p : ℕ) (q : Q) (h : Bits (k+r)) (a : (P p (k+r) q h).Path)
    {b : Bool} {q' : Q} (ok : (P p (k+r) q h).report a = some (b,q')) :
    Function.Injective (child P r k p q h a ok) := by
  intro n₁ n₂ eq
  unfold child at eq
  have first := Sum.inr.inj eq
  have second := eq_of_heq (Sigma.mk.inj first).2
  have third := eq_of_heq (Sigma.mk.inj second).2
  exact (cast_inj _).mp third

theorem child_location (r k p : ℕ) (q : Q) (h : Bits (k+r)) (a : (P p (k+r) q h).Path)
    {b : Bool} {q' : Q} (ok : (P p (k+r) q h).report a = some (b,q')) (n : Node P r k (p+1) q') :
    location P (r+1) k p q (child P r k p q h a ok n) = location P r k (p+1) q' n := by
  have relabel {S : Q → Type} (next : ∀ q, S q → Site Q) (o : Option (Bool × Q))
      (valid : o = some (b,q')) (t : S q') :
      childLocation next o (cast (congrArg (descend S) valid.symm) t) = next q' t := by
    subst o
    rfl
  unfold child
  rw [location]
  exact relabel (location P r k (p+1)) _ ok n

/-- A legal walk keeps the raw fine path used to choose its next node. -/
inductive Walk : (r k p : ℕ) → Q → Type
  | here (r k p : ℕ) (q : Q) : Walk (r+1) k p q
  | next (r k p : ℕ) (q : Q) (h : Bits (k+r)) (a : (P p (k+r) q h).Path)
      (b : Bool) (q' : Q) (ok : (P p (k+r) q h).report a = some (b,q'))
      (tail : Walk r k (p+1) q') : Walk (r+1) k p q

def visited {r k p : ℕ} {q : Q} : Walk P r k p q → Node P r k p q
  | .here .. => .inl ()
  | .next r k p q h a _ _ ok tail => child P r k p q h a ok (visited tail)

def length {r k p : ℕ} {q : Q} : Walk P r k p q → ℕ
  | .here .. => 0
  | .next _ _ _ _ _ _ _ _ _ tail => length tail + 1

def reached {r k p : ℕ} {q : Q} : Walk P r k p q → Q
  | .here _ _ _ q => q
  | .next _ _ _ _ _ _ _ _ _ tail => reached tail

theorem visited_site {r k p : ℕ} {q : Q} (t : Walk P r k p q) :
    let s := location P r k p q (visited P t)
    s.pos = p + length P t ∧ s.width + length P t + 1 = k + r ∧ s.coord = reached P t := by
  induction t with
  | here r k p q => simp [visited,length,reached,Nat.add_assoc]
  | next r k p q h a b q' ok tail ih =>
    simp only [visited,child_location,length,reached]
    rcases ih with ⟨pos,width,coord⟩
    refine ⟨?_,?_,coord⟩ <;> omega

theorem visited_depth {r k p : ℕ} {q : Q} (t : Walk P r k p q) :
    (depth P (visited P t)).val = length P t := by
  have loc := (visited_site P t).1
  change (location P r k p q (visited P t)).pos-p = length P t
  omega

def remaining {r k p : ℕ} {q : Q} : Walk P r k p q → ℕ
  | .here r .. => r+1
  | .next _ _ _ _ _ _ _ _ _ tail => remaining tail

def position {r k p : ℕ} {q : Q} : Walk P r k p q → ℕ
  | .here _ _ p _ => p
  | .next _ _ _ _ _ _ _ _ _ tail => position tail

def graft {r k p : ℕ} {q : Q} : (t : Walk P r k p q) →
    Walk P (remaining P t) k (position P t) (reached P t) → Walk P r k p q
  | .here _ _ _ _, u => u
  | .next r k p q h a b q' ok t, u => .next r k p q h a b q' ok (graft t u)

theorem remaining_len {r k p : ℕ} {q : Q} (t : Walk P r k p q) : remaining P t + length P t = r := by
  induction t with
  | here => simp [remaining,length]
  | next _ _ _ _ _ _ _ _ _ _ ih => simp [remaining,length,← Nat.add_assoc,ih]

theorem position_len {r k p : ℕ} {q : Q} (t : Walk P r k p q) : position P t = p + length P t := by
  induction t with
  | here => simp [position,length]
  | next _ _ _ _ _ _ _ _ _ _ ih => simp [position,length,ih]; omega

theorem graft_length {r k p : ℕ} {q : Q} (t : Walk P r k p q)
    (u : Walk P (remaining P t) k (position P t) (reached P t)) :
    length P (graft P t u) = length P t + length P u := by
  induction t with
  | here => exact (Nat.zero_add (length P u)).symm
  | next _ _ _ _ _ _ _ _ _ tail ih =>
    change length P (graft P tail u)+1 = (length P tail+1)+length P u
    calc
      _ = (length P tail + length P u)+1 := congrArg (fun n => n+1) (ih u)
      _ = _ := by omega

theorem graft_depth {r k p : ℕ} {q : Q} (t : Walk P r k p q)
    (u : Walk P (remaining P t) k (position P t) (reached P t)) :
    (depth P (visited P (graft P t u))).val = (depth P (visited P t)).val + length P u := by
  rw [visited_depth,visited_depth,graft_length]

end Tree

section DepthBank

open private OwfCommit.CHVQueryExecution.includeBasis OwfCommit.CHVQueryExecution.extendGate
  OwfCommit.CHVQueryExecution.extendGate_apply OwfCommit.CHVQueryExecution.extendGate_star
  OwfCommit.CHVQueryExecution.extendGate_unitary from OwfCommit.Extraction.CHV.QueryExecution

attribute [local instance] nodeFintype

variable {Q : Type} {d : ℕ} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  (r k p : ℕ) (q : Q)

local notation "Nodes" => (Node P r k p q)

private abbrev Records (n : Nodes) :=
  Σ h : Bits (location P r k p q n).width,
    Σ a : (nodeRows P n h).Path, Fin ((nodeRows P n h).instrument.rank a)

def room (i : Fin r) : ℕ :=
  Finset.univ.sup fun n : Nodes => if depth P n = i then Fintype.card (Records P r k p q n) else 0

abbrev Slot (i : Fin r) := Fin (room P r k p q i + 1)

abbrev Global := Space (d := d) (Slot P r k p q)

/-- The physical qubit budget has one register per depth. This is a
dimension bound for the returned finite carrier. -/
theorem bank_width_le :
    Fintype.card (Bank (Slot P r k p q)) ≤ 2 ^ (∑ i : Fin r, Nat.clog 2 (room P r k p q i+1)) := by
  rw [Fintype.card_pi,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog Nat.one_lt_two _

theorem room_ge (n : Nodes) : Fintype.card (Records P r k p q n) ≤ room P r k p q (depth P n) := by
  unfold room
  exact (le_of_eq (ite_eq_left rfl).symm).trans
    (Finset.le_sup (f := fun t : Nodes => if depth P t = depth P n then Fintype.card (Records P r k p q t) else 0)
      (Finset.mem_univ n))

private def encodeSlot (n : Nodes) : CHVFullSpaceNode.Workspace (nodeRows P n) →
    Slot P r k p q (depth P n)
  | none => 0
  | some a => Fin.castLE (Nat.succ_le_succ (room_ge P r k p q n)) ((Fintype.equivFin (Records P r k p q n) a).succ)

/-- Every node at this depth uses the same blank and injects its native
tagged records into the shared maximum-width register. -/
def slotEmbedding (n : Nodes) :
    CHVFullSpaceNode.Workspace (nodeRows P n) ↪ Slot P r k p q (depth P n) where
  toFun := encodeSlot P r k p q n
  inj' := by
    intro x y e
    have val := congrArg Fin.val e
    rcases x with _ | x <;> rcases y with _ | y
    · rfl
    · simp [encodeSlot] at val
    · simp [encodeSlot] at val
    · congr 1
      apply (Fintype.equivFin (Records P r k p q n)).injective
      apply Fin.ext
      exact Nat.succ.inj val

@[simp] theorem slotEmbedding_blank (n : Nodes) : slotEmbedding P r k p q n none = 0 := rfl

def activeEmbedding (n : Nodes) :
    Fin (CHVFullSpaceNode.dim (nodeRows P n)) ↪ Active (d := d) (Slot P r k p q) (depth P n) :=
  (CHVFullSpaceNode.layout (nodeRows P n)).symm.toEmbedding.trans
    ((Function.Embedding.refl (Fin d)).prodMap (slotEmbedding P r k p q n))

private abbrev localRow (n : Nodes) := Bits (location P r k p q n).width

private def inputBlock (n : Nodes) := OwfCommit.CHVQueryExecution.includeBasis (activeEmbedding P r k p q n)

def activeGate (n : Nodes) (h : localRow P r k p q n) :
    Matrix (Active (d := d) (Slot P r k p q) (depth P n)) (Active (d := d) (Slot P r k p q) (depth P n)) ℂ :=
  OwfCommit.CHVQueryExecution.extendGate (activeEmbedding P r k p q n)
    (CHVFullSpaceNode.gate (nodeRows P n) h)

theorem activeGate_gram (n : Nodes) (h : localRow P r k p q n) :
    (activeGate P r k p q n h)ᴴ * activeGate P r k p q n h = 1 :=
  OwfCommit.CHVQueryExecution.extendGate_unitary _ _ (CHVFullSpaceNode.gate_gram (nodeRows P n) h)

def nativeGate (n : Nodes) (h : localRow P r k p q n) :
    Matrix (Global P r k p q) (Global P r k p q) ℂ :=
  lift (Slot P r k p q) (depth P n) (activeGate P r k p q n h)

theorem nativeGate_gram (n : Nodes) (h : localRow P r k p q n) :
    (nativeGate P r k p q n h)ᴴ * nativeGate P r k p q n h = 1 := by
  rw [nativeGate,lift_adjoint,← lift_mul,activeGate_gram]
  ext x y : 1
  by_cases same : x = y
  · subst y; simp [lift]
  · simp [lift,same]

def nativeInjection (n : Nodes) (rest : Rest (Slot P r k p q) (depth P n)) :
    Matrix (Global P r k p q) (Fin (CHVFullSpaceNode.dim (nodeRows P n))) ℂ :=
  inject (Slot P r k p q) (depth P n) rest * inputBlock P r k p q n

/-- The literal full-space unitary is the restriction of the global
unitary on the active node coordinates, even on nonblank active states. -/
theorem nativeGate_injection (n : Nodes) (h : localRow P r k p q n)
    (rest : Rest (Slot P r k p q) (depth P n)) :
    nativeGate P r k p q n h * nativeInjection P r k p q n rest =
      nativeInjection P r k p q n rest * CHVFullSpaceNode.gate (nodeRows P n) h := by
  rw [nativeGate,nativeInjection,← Matrix.mul_assoc,lift_inject,Matrix.mul_assoc]
  rw [activeGate,inputBlock,OwfCommit.CHVQueryExecution.extendGate_apply,← Matrix.mul_assoc]

/-- Use the common allocation coherently over the finite row and node
register. All branches share the same sender space. -/
abbrev Query := Σ n : Nodes, localRow P r k p q n

def controlledGate : Matrix (Global P r k p q × Query P r k p q) (Global P r k p q × Query P r k p q) ℂ :=
  blockDiagonal fun a => nativeGate P r k p q a.1 a.2

theorem controlledGate_gram : (controlledGate P r k p q)ᴴ * controlledGate P r k p q = 1 := by
  rw [controlledGate,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  simp only [nativeGate_gram]
  exact Matrix.blockDiagonal_one

theorem nativeGate_future (n : Nodes) (h : localRow P r k p q n) (i : Fin r) (future : i ≠ depth P n)
    {x y : Global P r k p q} (moved : x.2 i ≠ y.2 i) : nativeGate P r k p q n h x y = 0 :=
  lift_inactive _ _ _ future _ moved

def nativeWord (calls : List (Query P r k p q)) : Word (d := d) (Slot P r k p q) :=
  calls.map fun call => ⟨depth P call.1,activeGate P r k p q call.1 call.2⟩

/-- A sequence of literal native gates leaves every later bank in its
initial blank support. No product or purity assumption on sender data or
other banks is needed. -/
theorem nativeWord_future (i : Fin r) (calls : List (Query P r k p q))
    (later : ∀ call ∈ calls, depth P call.1 < i) (ρ : Matrix (Global P r k p q) (Global P r k p q) ℂ)
    (blank : BlankSupported (Slot P r k p q) i 0 ρ) :
    let M := run (Slot P r k p q) (nativeWord P r k p q calls)
    BlankSupported (Slot P r k p q) i 0 (M * ρ * Mᴴ) := by
  refine run_blank _ i 0 _ ?_ ρ blank
  intro step seen
  obtain ⟨call,mem,rfl⟩ := List.mem_map.mp seen
  exact (later call mem).ne'

end DepthBank

section Native

open NativeSenderOpening OperationalPooledCHV CHVPrefixExecution PublicHashKey

/-- Actual native prompt/reply instruments determine the tree and all
depth-bank dimensions, from one bounded selected-source coordinate. -/
abbrev nativeRows (C : Circuit) (valid : Transcript → Bool) (offset pos w : ℕ)
    (q : CHVWireOracle.Coordinate C) :=
  CHVCoherentRow.rowProgram C valid offset pos w q

set_option quotPrecheck false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))

abbrev selectedRows (pick : Pick X) :=
  nativeRows X.recorder.circuit ((ExchangeGrammar.rule I.wire f).valid n) (CHVWireOracle.selectedOffset X c j pick)

abbrev selectedSpace (pick : Pick X) (rounds width : ℕ) (q : Coord X) :=
  Global (selectedRows X c j pick) rounds width 0 q

end Native

end
end OwfCommit.CHVGlobalPadding
