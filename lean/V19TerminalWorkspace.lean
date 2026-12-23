import V19TrialDilation

/-! The coherent read retains the rectangular output coordinate inside a
Kraus record. Keep that coordinate when tracing out the physical path. -/
namespace OwfCommit.V19TerminalWorkspace

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments V19TrialDilation
open scoped Classical Kronecker

noncomputable section

/-- A fixed earlier Kraus path embeds each later branch into the whole instrument. -/
structure Prefix {X : Type} [Fintype X] {d : ℕ} (inner outer : Instrument X d) where
  index : ∀ x, Fin (inner.rank x) ↪ Fin (outer.rank x)
  gate : Operator d
  kraus : ∀ x j, outer.kraus x (index x j) = inner.kraus x j * gate

namespace Prefix

variable {X Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}

def refl (I : Instrument X d) : Prefix I I where
  index _ := Function.Embedding.refl _
  gate := 1
  kraus x j := (Matrix.mul_one (I.kraus x j)).symm

def comp {inner mid outer : Instrument X d} (P : Prefix inner mid) (Q : Prefix mid outer) :
    Prefix inner outer where
  index x := (P.index x).trans (Q.index x)
  gate := P.gate * Q.gate
  kraus x j := by
    change outer.kraus x (Q.index x (P.index x j)) = _
    rw [Q.kraus, P.kraus, Matrix.mul_assoc]

/-- Retain one specified Kraus path of the first instrument in a two-stage composition. -/
def thenBranch (I : Instrument Ω d) (next : Ω → Instrument X d) (o : Ω)
    (k : Fin (I.rank o)) : Prefix (next o) (InstrumentComposition.thenBranch I next) where
  index x := by
    let e := Fintype.equivFin (Σ u, Fin (I.rank u) × Fin ((next u).rank x))
    exact ⟨fun j => e ⟨o,k,j⟩, fun _ _ h => by
      have h := e.injective h
      injection h with same value
      exact congrArg Prod.snd value⟩
  gate := I.kraus o k
  kraus x j := by
    let e := Fintype.equivFin (Σ u, Fin (I.rank u) × Fin ((next u).rank x))
    let p := e.symm (e ⟨o,k,j⟩)
    change (next p.1).kraus x p.2.2 * I.kraus p.1 p.2.1 = _
    dsimp only [p]
    rw [Equiv.symm_apply_apply]

private def retarget {inner newInner outer : Instrument X d} (same : inner = newInner)
    (path : Prefix inner outer) : Prefix newInner outer where
  index x := ⟨fun j => path.index x (Fin.cast (congrArg (fun I => I.rank x) same.symm) j),
    by subst newInner; exact (path.index x).injective⟩
  gate := path.gate
  kraus x j := by
    subst newInner
    exact path.kraus x j

private def retargetOuter {inner outer newOuter : Instrument X d} (same : outer = newOuter)
    (path : Prefix inner outer) : Prefix inner newOuter where
  index x := ⟨fun j => Fin.cast (congrArg (fun I => I.rank x) same) (path.index x j),
    by subst newOuter; exact (path.index x).injective⟩
  gate := path.gate
  kraus x j := by
    subst newOuter
    exact path.kraus x j

section Native

variable {C : Circuit} {P : BitProtocol} {n : ℕ}
  (abort : X) (live : Transcript → Bool)
  (T : Terminal (C := C) (P := P) (n := n) (X := X))
  (tape : Bits (P.receiverCoins n))

/-- One actual sender Kraus coordinate that takes a specified live public route. -/
def before (j : ℕ) (t : Transcript) (c : C.Control) (o : Fin (C.send j t c).outcomes)
    (k : Fin ((C.send j t c).instrument.rank o)) (t' : Transcript) (c' : C.Control)
    (h : destination (C := C) (P := P) (n := n) live tape t ((C.send j t c).report o) =
      some (t',c')) :
    Prefix (T tape t' c') (V19TrialDilation.before abort live T j tape t c) := by
  let I := C.send j t c
  let next := fun u => route abort T tape (destination live tape t (I.report u))
  have same : next o = T tape t' c' := by
    dsimp only [next, I]
    rw [h]
    rfl
  exact retarget same (thenBranch I.instrument next o k)

@[simp] theorem before_gate (j : ℕ) (t : Transcript) (c : C.Control)
    (o : Fin (C.send j t c).outcomes) (k : Fin ((C.send j t c).instrument.rank o))
    (t' : Transcript) (c' : C.Control)
    (h : destination (C := C) (P := P) (n := n) live tape t ((C.send j t c).report o) =
      some (t',c')) :
    (before abort live T tape j t c o k t' c' h).gate = (C.send j t c).instrument.kraus o k :=
  rfl

variable (offset : ℕ)

/-- A declared live path lists one Kraus coordinate per actual native send. -/
inductive LivePath (live : Transcript → Bool) (tape : Bits (P.receiverCoins n)) (offset : ℕ) :
    ℕ → Transcript → C.Control → Transcript → C.Control → Type where
  | nil (t : Transcript) (c : C.Control) : LivePath live tape offset 0 t c t c
  | snoc {len : ℕ} {t : Transcript} {c : C.Control} {u : Transcript} {a : C.Control}
      (path : LivePath live tape offset len t c u a)
      (o : Fin (C.send (offset + len) u a).outcomes)
      (k : Fin ((C.send (offset + len) u a).instrument.rank o))
      (v : Transcript) (b : C.Control)
      (go : destination (C := C) (P := P) (n := n) live tape u ((C.send (offset + len) u a).report o) =
        some (v,b)) : LivePath live tape offset (len + 1) t c v b

/-- Multiply the actual Kraus matrices from the sender, in chronological action order. -/
def LivePath.gate {len : ℕ} {t : Transcript} {c : C.Control} {u : Transcript} {a : C.Control}
    (path : LivePath (C := C) live tape offset len t c u a) : Operator C.memory := by
  induction path with
  | nil t c => exact 1
  | @snoc len t c u a prior o k v b go product =>
    exact (C.send (offset + len) u a).instrument.kraus o k * product

/-- Embed the requested terminal Kraus matrices along the complete live path. -/
def beforeSuffix {len : ℕ} {t : Transcript} {c : C.Control} {u : Transcript} {a : C.Control}
    (path : LivePath (C := C) live tape offset len t c u a) :
    Prefix (T tape u a) (V19TrialDilation.beforeSuffix abort live offset len T tape t c) := by
  induction path generalizing T with
  | nil t c => exact refl (T tape t c)
  | @snoc len t c u a path o k v b go ih =>
    exact (before abort live T tape (offset + len) u a o k v b go).comp
      (ih (V19TrialDilation.before abort live T (offset + len)))

@[simp] theorem beforeSuffix_gate {len : ℕ} {t : Transcript} {c : C.Control}
    {u : Transcript} {a : C.Control} (path : LivePath (C := C) live tape offset len t c u a) :
    (beforeSuffix abort live T tape offset path).gate = path.gate := by
  induction path generalizing T with
  | nil t c => rfl
  | @snoc len t c u a path o k v b go ih =>
    exact congrArg ((C.send (offset + len) u a).instrument.kraus o k * ·)
      (ih (V19TrialDilation.before abort live T (offset + len)))

end Native
end Prefix

section Recovery

variable {X : Type} [Fintype X] {d e r : ℕ}
  (I : V19ReadInstrument.Read X d e) (blank : Fin d)

/-- The squared representation moves the rectangular output coordinate to
the record while putting the data register in the same blank basis state. -/
theorem asInstrument_kraus_blank (x : X) (k : Fin I.size) (z : Fin e) (j : Fin d) :
    (I.asInstrument blank).kraus x (finProdFinEquiv (k,z)) blank j =
      if I.report k = x then I.kraus k z j else 0 := by
  let p := (finProdFinEquiv : Fin I.size × Fin e ≃ Fin (I.size * e)).symm (finProdFinEquiv (k,z))
  change (if I.report p.1 = x then (Matrix.of fun a b => if a = blank then I.kraus p.1 p.2 b else 0)
      else (0 : Operator d)) blank j = _
  have hp : p = (k,z) := (finProdFinEquiv : Fin I.size × Fin e ≃ Fin (I.size * e)).symm_apply_apply _
  rw [hp]
  by_cases h : I.report k = x <;> simp [h, Matrix.of_apply]

variable (J : Instrument X d) (x : X) (index : Fin (I.size * e) ↪ Fin (J.rank x))

/-- The basis row remembers both the original rectangular Kraus path and
the output coordinate. `index` also locates this path in a composed trial. -/
def recordRow (p : Fin I.size × Fin e) : Fin (d * InstrumentDilation.workspace J) :=
  InstrumentDilation.coordinate J (blank, some ⟨x,index (finProdFinEquiv p)⟩)

theorem recordRow_injective : Function.Injective (recordRow I blank J x index) := by
  intro p q h
  have same := congrArg Prod.snd ((InstrumentDilation.coordinate J).injective h)
  have numeric := congrArg (fun a : InstrumentDilation.Record J => a.map fun s => s.2.val) same
  exact finProdFinEquiv.injective (index.injective (Fin.ext (Option.some.inj numeric)))

/-- Embed the rectangular output and its original path label as an
orthogonal coordinate subspace of the coherent workspace. -/
def inclusion : Matrix (Fin (d * InstrumentDilation.workspace J)) (Fin I.size × Fin e) ℂ :=
  fun a p => if a = recordRow I blank J x index p then 1 else 0

theorem inclusion_isometry : (inclusion I blank J x index)ᴴ * inclusion I blank J x index = 1 := by
  ext p q : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (recordRow I blank J x index p) (Finset.mem_univ _)]
  · simp only [inclusion, Matrix.conjTranspose_apply, ite_true, star_one, one_mul, Matrix.one_apply,
      (recordRow_injective I blank J x index).eq_iff]
  · intro a _ h
    simp [inclusion, h, Matrix.conjTranspose_apply]

theorem inclusion_supported : V19TrialDilation.projector J (fun y => decide (y = x)) *
    inclusion I blank J x index = inclusion I blank J x index := by
  ext a p : 1
  rw [V19TrialDilation.projector, EdgeDephasing.selectionProjector, Matrix.diagonal_mul]
  by_cases h : a = recordRow I blank J x index p
  · subst a
    simp [inclusion, recordRow]
  · simp [inclusion,h]

/-- Undo the coordinate embedding while keeping the reference and the
original rectangular path as separate registers. -/
def retain (σ : JointOperator (d * InstrumentDilation.workspace J) r) :
    Matrix ((Fin I.size × Fin e) × Fin r) ((Fin I.size × Fin e) × Fin r) ℂ :=
  let E := inclusion I blank J x index ⊗ₖ (1 : Operator r)
  Eᴴ * σ * E

theorem retain_eq_submatrix (σ : JointOperator (d * InstrumentDilation.workspace J) r) :
    retain I blank J x index σ =
      σ.submatrix (fun p => (recordRow I blank J x index p.1,p.2))
        (fun p => (recordRow I blank J x index p.1,p.2)) := by
  let row (p : (Fin I.size × Fin e) × Fin r) := (recordRow I blank J x index p.1,p.2)
  let E := inclusion I blank J x index ⊗ₖ (1 : Operator r)
  have apply_E (a : Fin (d * InstrumentDilation.workspace J) × Fin r) (p : (Fin I.size × Fin e) × Fin r) :
      E a p = if a = row p then 1 else 0 := by
    obtain ⟨a,u⟩ := a
    obtain ⟨p,v⟩ := p
    by_cases h : a = recordRow I blank J x index p <;> by_cases hv : u = v <;>
      simp [E, row, inclusion,h,hv]
  change Eᴴ * σ * E = σ.submatrix row row
  ext p q : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (row q) (Finset.mem_univ _)]
  · simp only [apply_E, ite_true, mul_one, Matrix.submatrix_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (row p) (Finset.mem_univ _)]
    · simp only [Matrix.conjTranspose_apply, apply_E, ite_true, star_one, one_mul]
    · intro a _ h
      simp [Matrix.conjTranspose_apply, apply_E, h]
  · intro a _ h
    simp [apply_E,h]

/-- Apply the actual initialized coherent forward gate and select a word.
The reference register is carried without modification. -/
def selected (ρ : JointOperator d r) : JointOperator (d * InstrumentDilation.workspace J) r :=
  let E := (V19TrialDilation.projector J (fun y => decide (y = x)) *
    ((V19TrialDilation.forward J : Operator (d * InstrumentDilation.workspace J)) *
      V19TrialDilation.init J)) ⊗ₖ (1 : Operator r)
  E * ρ * Eᴴ

/-- A block of the selected state, preserving separate output and reference
indices on its two sides. -/
def block (k l : Fin I.size) (σ : JointOperator (d * InstrumentDilation.workspace J) r) : JointOperator e r :=
  σ.submatrix (fun p => (recordRow I blank J x index (k,p.1),p.2))
    (fun q => (recordRow I blank J x index (l,q.1),q.2))

/-- Trace out only the original path; both output coordinates survive. -/
def recover (σ : JointOperator (d * InstrumentDilation.workspace J) r) : JointOperator e r :=
  ∑ k, block I blank J x index k k σ

/-- Recovery is exactly compression to the selected coordinate subspace
followed by partial trace over the original rectangular Kraus path. -/
theorem recover_eq_trace (σ : JointOperator (d * InstrumentDilation.workspace J) r) :
    recover I blank J x index σ =
      ∑ k : Fin I.size, (retain I blank J x index σ).submatrix
        (fun p : Fin e × Fin r => ((k,p.1),p.2)) (fun p : Fin e × Fin r => ((k,p.1),p.2)) := by
  simp only [recover, block, retain_eq_submatrix, Matrix.submatrix_submatrix]
  rfl

variable (gate : Operator d)
  (realizes : ∀ j, J.kraus x (index j) = (I.asInstrument blank).kraus x j * gate)

include realizes in
/-- Recover all entries, including off-diagonal entries within each
rectangular path and coherences between two paths before tracing them. -/
theorem block_selected (ρ : JointOperator d r) (k l : Fin I.size) :
    block I blank J x index k l (selected J x ρ) =
      if I.report k = x ∧ I.report l = x then
        let K := (I.kraus k * gate) ⊗ₖ (1 : Operator r)
        let L := (I.kraus l * gate) ⊗ₖ (1 : Operator r)
        K * ρ * Lᴴ
      else 0 := by
  let E := (V19TrialDilation.projector J (fun y => decide (y = x)) * InstrumentDilation.embed J) ⊗ₖ (1 : Operator r)
  let K (j : Fin I.size) := (if I.report j = x then I.kraus j * gate else 0) ⊗ₖ (1 : Operator r)
  have row (j : Fin I.size) (p : Fin e × Fin r) (q : Fin d × Fin r) :
      E (recordRow I blank J x index (j,p.1),p.2) q = K j p q := by
    rcases p with ⟨z,u⟩
    rcases q with ⟨v,w⟩
    have entry : (J.kraus x (index (finProdFinEquiv (j,z)))) blank v =
        (if I.report j = x then I.kraus j * gate else 0) z v := by
      rw [realizes, Matrix.mul_apply]
      by_cases h : I.report j = x
      · simp only [asInstrument_kraus_blank, h, ite_true, Matrix.mul_apply]
      · simp [asInstrument_kraus_blank, h]
    simp [E, K, recordRow, V19TrialDilation.projector, EdgeDephasing.selectionProjector,
      Matrix.diagonal_mul, ← entry]
  unfold selected
  rw [V19TrialDilation.forward_initialized]
  have matrix : block I blank J x index k l (E * ρ * Eᴴ) = K k * ρ * (K l)ᴴ := by
    ext p q : 1
    simp only [block, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, row]
  change block I blank J x index k l (E * ρ * Eᴴ) = _
  rw [matrix]
  by_cases hk : I.report k = x <;> by_cases hl : I.report l = x <;> simp [K,hk,hl]

include realizes in
/-- The path trace gives the original rectangular Kraus branch acting on
the prefixed input. This is an equality on data and reference, with the
word's Born weight included. -/
theorem recover_selected (ρ : JointOperator d r) :
    recover I blank J x index (selected J x ρ) =
      ∑ k, if I.report k = x then
        let K := (I.kraus k * gate) ⊗ₖ (1 : Operator r)
        K * ρ * Kᴴ
      else 0 := by
  unfold recover
  apply Finset.sum_congr rfl
  intro k _
  rw [block_selected I blank J x index gate realizes]
  simp only [and_self]

/-- In particular, the coherent dilation of the terminal square read
recovers the rectangular branch with its original reference. -/
theorem terminal_recovery (x : X) (ρ : JointOperator d r) :
    recover I blank (I.asInstrument blank) x (Function.Embedding.refl _)
      (selected (I.asInstrument blank) x ρ) =
      ∑ k, if I.report k = x then
        let K := I.kraus k ⊗ₖ (1 : Operator r)
        K * ρ * Kᴴ
      else 0 := by
  simpa only [Matrix.mul_one] using recover_selected I blank (I.asInstrument blank) x
    (Function.Embedding.refl _) 1 (by
      intro j
      change (I.asInstrument blank).kraus x j = (I.asInstrument blank).kraus x j * 1
      rw [Matrix.mul_one]) ρ

end Recovery

section Native

open PrefixExecution V19PublicKey V19KeyInjection V19BranchExecution

variable {len : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily len)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)

private abbrev S := V19Grid.schedule I.wire f
private abbrev P := R.protocol (S I f).copies.protocol

variable (i : Fin ((S I f).copies.count n)) (L : V19InstrumentReflection.Implementation C)
  (negate : Bool) (positive : 1 ≤ n) (tape : Tape (S I f) n)

local notation "J" => V19TrialDilation.nativePostMask I f C R n i L negate positive tape
local notation "T" => V19TrialDilation.nativeTerminal I f C R n i L negate positive tape
local notation "digest" => answerAt (S I f) n i
local notation "start" => digest + 1
local notation "tailRounds" => BitProtocol.rounds (P I f R) n - start

/-- Locate a chosen live terminal row in the already compiled native
post-mask instrument, following the actual key reply and sender reports. -/
def nativePrefix (t : Transcript) (mask : Message) (c : C.Control)
    (t₀ : Transcript) (c₀ : C.Control)
    (key : destination (C := C) (P := P I f R) (n := n) (R.valid n) tape t (some (mask,c)) = some (t₀,c₀))
    (o : Fin (C.send digest t₀ c₀).outcomes) (j : Fin ((C.send digest t₀ c₀).instrument.rank o))
    (t₁ : Transcript) (c₁ : C.Control)
    (sent : destination (C := C) (P := P I f R) (n := n) (R.valid n) tape t₀ ((C.send digest t₀ c₀).report o) =
      some (t₁,c₁))
    (u : Transcript) (a : C.Control)
    (path : Prefix.LivePath (C := C) (P := P I f R) (n := n) (R.valid n) tape start tailRounds t₁ c₁ u a) :
    Prefix (T u a) (J t mask c) := by
  let terminal : V19TrialDilation.Terminal (C := C) (P := P I f R) (n := n) (X := Option (Bits (F.width n))) :=
    V19TrialDilation.nativeTerminal I f C R n i L negate positive
  let tail := V19TrialDilation.beforeSuffix (C := C) (P := P I f R) (n := n) none (R.valid n) start tailRounds terminal
  let first := V19TrialDilation.before (C := C) (P := P I f R) (n := n) none (R.valid n) tail digest
  have firstPath := Prefix.before (C := C) (P := P I f R) (n := n) none (R.valid n) tail tape digest t₀ c₀ o j t₁ c₁ sent
  have laterPath := Prefix.beforeSuffix (C := C) (P := P I f R) (n := n) none (R.valid n) terminal tape start path
  have wired : first tape t₀ c₀ = J t mask c := by
    change _ = V19TrialDilation.route none first tape
      (destination (C := C) (P := P I f R) (n := n) (R.valid n) tape t (some (mask,c)))
    rw [key]
    rfl
  exact Prefix.retargetOuter wired (laterPath.comp firstPath)

theorem nativePrefix_gate (t : Transcript) (mask : Message) (c : C.Control)
    (t₀ : Transcript) (c₀ : C.Control)
    (key : destination (C := C) (P := P I f R) (n := n) (R.valid n) tape t (some (mask,c)) = some (t₀,c₀))
    (o : Fin (C.send digest t₀ c₀).outcomes) (j : Fin ((C.send digest t₀ c₀).instrument.rank o))
    (t₁ : Transcript) (c₁ : C.Control)
    (sent : destination (C := C) (P := P I f R) (n := n) (R.valid n) tape t₀ ((C.send digest t₀ c₀).report o) =
      some (t₁,c₁))
    (u : Transcript) (a : C.Control)
    (path : Prefix.LivePath (C := C) (P := P I f R) (n := n) (R.valid n) tape start tailRounds t₁ c₁ u a) :
    (nativePrefix I f C R n i L negate positive tape t mask c t₀ c₀ key o j t₁ c₁ sent u a path).gate =
      path.gate * (C.send digest t₀ c₀).instrument.kraus o j := by
  simp only [nativePrefix, Prefix.retargetOuter, Prefix.comp]
  rw [Prefix.beforeSuffix_gate (C := C) (P := P I f R) (n := n) none (R.valid n)
    (V19TrialDilation.nativeTerminal I f C R n i L negate positive) tape start path]
  rfl

private def blankRegister (C : Circuit) : Fin C.memory := ⟨0, by
  apply Nat.pos_of_ne_zero
  intro h
  let _ : IsEmpty (Fin C.memory) := ⟨fun j => Nat.not_lt_zero j.val (h ▸ j.isLt)⟩
  have trace : (C.initial.density).trace = 0 := by simp [Matrix.trace]
  exact zero_ne_one (trace.symm.trans C.initial.normalized)⟩

private abbrev position (t : Transcript) (c : C.Control) : Position C (P I f R) n :=
  ⟨tape,t,c,C.initial⟩

private abbrev NativeRow (t : Transcript) (c : C.Control) :=
  V19SecondReadout.Row (S I f) R n i (localTest C (P I f R) n (position I f C R n tape t c))

/-- The exact rectangular reflection read is composed with the native
preparation so that it acts on the sender register at the terminal row. -/
abbrev nativeRead (t : Transcript) (c : C.Control) (row : NativeRow I f C R n i tape t c) :=
  let p := position I f C R n tape t c
  let physical := V19InstrumentReflection.ofUnitary C (P I f R) n p negate
    (L.implement t c) (L.initialized t c)
  (V19ReadInstrument.terminal row physical.gates (V19UnlistedOpening.publicWord row positive)).afterChannel
    (C.prepare t c)

private theorem nativeTerminal_eq (t : Transcript) (c : C.Control) (row : NativeRow I f C R n i tape t c)
    (parsed : V19SecondReadout.parse (S I f) R C n i (position I f C R n tape t c) = some row) :
    T t c = (nativeRead I f C R n i L negate positive tape t c row).asInstrument (blankRegister C) := by
  unfold V19TrialDilation.nativeTerminal V19ReadInstrument.native V19ReadInstrument.nativeReport
  dsimp only
  rw [parsed]
  have label : (V19UnlistedOpening.publicWord row positive).filter (fun _ => true) =
      V19UnlistedOpening.publicWord row positive := by
    cases V19UnlistedOpening.publicWord row positive <;> rfl
  change (V19ReadInstrument.terminal row _
    ((V19UnlistedOpening.publicWord row positive).filter (fun _ => true)) |>.afterChannel (C.prepare t c)).asInstrument _ = _
  rw [label]
  rfl

/-- Decode the terminal reflection's rectangular coordinates along a live
prefix of the exact compiled trial. -/
def nativeReadPrefix (t : Transcript) (mask : Message) (c : C.Control) (u : Transcript) (a : C.Control)
    (row : NativeRow I f C R n i tape u a)
    (parsed : V19SecondReadout.parse (S I f) R C n i (position I f C R n tape u a) = some row)
    (path : Prefix (T u a) (J t mask c)) :
    Prefix ((nativeRead I f C R n i L negate positive tape u a row).asInstrument (blankRegister C))
      (J t mask c) :=
  Prefix.retarget (nativeTerminal_eq I f C R n i L negate positive tape u a row parsed) path

/-- At a successful word of the composed post-mask dilation, recover the
native opening and reflection workspace on each live path. The terminal
dimension is that of the reached row, and any reference is retained. -/
theorem native_path_recovery (t : Transcript) (mask : Message) (c : C.Control) (u : Transcript) (a : C.Control)
    (row : NativeRow I f C R n i tape u a)
    (parsed : V19SecondReadout.parse (S I f) R C n i (position I f C R n tape u a) = some row)
    (path : Prefix (T u a) (J t mask c)) (word : Bits (F.width n)) {r : ℕ}
    (ρ : JointOperator C.memory r) :
    let I₀ := nativeRead I f C R n i L negate positive tape u a row
    let embedding := nativeReadPrefix I f C R n i L negate positive tape t mask c u a row parsed path
    recover I₀ (blankRegister C) (J t mask c) (some word) (embedding.index (some word))
        (selected (J t mask c) (some word) ρ) =
      ∑ k, if I₀.report k = some word then
        let K := (I₀.kraus k * path.gate) ⊗ₖ (1 : Operator r)
        K * ρ * Kᴴ
      else 0 := by
  dsimp only
  let embedding := nativeReadPrefix I f C R n i L negate positive tape t mask c u a row parsed path
  refine (recover_selected _ _ _ (some word) _ _ (embedding.kraus (some word)) ρ).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases he : (nativeRead I f C R n i L negate positive tape u a row).report k = some word
  · simp [he, embedding]
    rfl
  · simp [he]

end Native
end
end OwfCommit.V19TerminalWorkspace
