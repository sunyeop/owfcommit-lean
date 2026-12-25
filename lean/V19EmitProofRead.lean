import V19EmitProofNode

/-! The actual initialized memory columns. Workspace measurement and
subsequent partial trace leave just one nonzero discard path for each
tag, including when a Record preceded the response. -/
namespace OwfCommit.V19EmitProofRead

open Matrix ClassicalInteraction V19HeavyParentInstrument V19PropagateProof
open V19CHVFullSpaceNode V19EmitProofSlice V19EmitProofBank V19EmitProofCoin
open V19EmitProofObserved V19EmitProofTrial V19EmitProofRow V19EmitProofProjection
open V19EmitProofRewind V19EmitProofRecord V19EmitProofBudget
open private OwfCommit.V19CHVFullSpaceNode.getLive
  OwfCommit.V19CHVFullSpaceNode.getSwitched OwfCommit.V19CHVFullSpaceNode.workspaceIndex
  OwfCommit.V19CHVFullSpaceNode.discard_left OwfCommit.V19CHVFullSpaceNode.select_left
  from V19CHVFullSpaceNode
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (c : Coin) (r : ℕ)
local notation "D" => V19CHVFullSpaceNode.dim P
local notation "J" => initRegister P
local notation "T" => OutputChannel.discard d (workspaceDim P)
local notation "Y" => Bits (w+1)
local notation "N" => probes c r
local notation "M" => grid c r

def expose (s : Workspace P) (A : Operator D) : Operator d :=
  (A * J).submatrix (fun i => basis P i s) id

theorem expose_eq (s : Workspace P) (A : Operator D) (E : Operator d) :
    Jᴴ * ((select P s * A)ᴴ * lifted T E * (select P s * A)) * J =
      (expose P s A)ᴴ * E * expose P s A := by
  let K (i : Fin (workspaceDim P)) := (T).kraus i * (select P s * A) * J
  have k (t : Workspace P) :
      K (OwfCommit.V19CHVFullSpaceNode.workspaceIndex P t) =
        if t = s then expose P t A else 0 := by
    unfold K
    rw [Matrix.mul_assoc,Matrix.mul_assoc (select P s),
      OwfCommit.V19CHVFullSpaceNode.discard_left, OwfCommit.V19CHVFullSpaceNode.select_left]
    by_cases e : t = s <;> simp [e,expose]
  calc
    _ = ∑ i, (K i)ᴴ * E * K i := by
      simp only [lifted,K, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
      rfl
    _ = _ := by
      rw [← (OwfCommit.V19CHVFullSpaceNode.workspaceIndex P).sum_comp,
        Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
      · rw [k,ite_eq_left rfl]
      · intro t _ ne
        rw [k,ite_eq_right ne,Matrix.mul_zero]

def success (y : Y) (a : Tag P c) :=
  expose P a.2 (slice (clean (pair P c y) N) a.1)

def reply (a : Tag P c) := OwfCommit.V19CHVFullSpaceNode.getLive (out P c a)

def switched (p : Y × Tag P c) :=
  expose P p.2.2 (slice (clean (pair P c p.1) N) p.2.1 * column P c.η N M p.1)

def report (p : Y × Tag P c) :=
  (reply P c p.2).map (fun (h,b,q) => (h,b,q,p.1))

open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput

private theorem pull_map {X Z : Type} {d : ℕ} (A : Program X d)
    (f : X → Z) (E : Z → Operator d) :
    pull (OwfCommit.V19CHVSourceInput.reportMap A f) E = pull A (fun x => E (f x)) := rfl

theorem normal (y : Y) (E : Option (Bits w × Bool × Q) → Operator d) (abort : E none = 0) :
    pull (finishRow P (V19EmitProofNode.rewind P c r y)) E =
      ∑ a, (success P c r y a)ᴴ * E (reply P c a) * success P c r y a := by
  rw [pull_finish, V19EmitProofNode.rewind,pull_map,V19EmitProofRespond.respond,pull_trial]
  · rw [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    exact expose_eq P a.2 _ _
  · change lifted T (E none) = 0
    simp [abort,lifted]

private theorem continuation (y : Y)
    (E : Option (Bits w × Bool × Q × Y) → Operator d) (abort : E none = 0) :
    pull (V19EmitProofNode.next P c r (some y))
      (fun x => lifted T (E (OwfCommit.V19CHVFullSpaceNode.getSwitched x))) =
      ∑ a, (read P c (clean (pair P c y) N) a)ᴴ * lifted T (E (report P c (y,a))) *
        read P c (clean (pair P c y) N) a := by
  rw [V19EmitProofNode.next,pull_map,V19EmitProofRespond.respond,pull_trial]
  · apply Finset.sum_congr rfl
    intro a _
    have eq : OwfCommit.V19CHVFullSpaceNode.getSwitched
        ((out P c a).map (fun (h,b,q) => (h,b,q,y))) = report P c (y,a) := by
      unfold report reply
      rcases out P c a with _ | ⟨h,b,_|q⟩ <;> rfl
    rw [eq]
  · change lifted T (E none) = 0
    simp [abort,lifted]

private theorem combine (s : Workspace P) (A B : Operator D) (E : Operator d) :
    Jᴴ * (Bᴴ * ((select P s * A)ᴴ * lifted T E * (select P s * A)) * B) * J =
      (expose P s (A*B))ᴴ * E * expose P s (A*B) := by
  rw [← expose_eq]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem switching (hr : 0 < r) (E : Option (Bits w × Bool × Q × Y) → Operator d)
    (abort : E none = 0) :
    pull (finishRow P (V19EmitProofNode.switch P c r hr)) E =
      ∑ p, (switched P c r p)ᴴ * E (report P c p) * switched P c r p := by
  rw [pull_finish,V19EmitProofNode.switch,pull_map,pull_continueWith,
    V19EmitProofCapture.capture,pull_trial]
  · simp only [continuation P c r _ E abort,Matrix.mul_sum,Matrix.sum_mul]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro a _
    exact combine P a.2 (slice (clean (pair P c y) N) a.1) (column P c.η N M y)
      (E (report P c (y,a)))
  · rw [V19EmitProofNode.next]
    apply pull_pure_zero
    change lifted T (E none) = 0
    simp [abort,lifted]

end
end OwfCommit.V19EmitProofRead
