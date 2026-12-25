import V19FlowProofBorn
import V19PathProofMatch
import V19PhysicalReadout

/-! Acceptance of a coherent schedule at the level of operators on the entire private input register. -/
namespace OwfCommit.V19GuessProofPaths

open ClassicalInteraction Matrix V19FiniteGateSet
open V19FlowProofPlan (Plan eval Bounded detect)
open V19PathProofSpec (Realization)
open V19PathProofColumns (Path index amplitude success success_eq)
open V19PathProofTree (traces)
open V19FlowProofPaths (pathValue)
open V19PhysicalReadout (Dilation)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open V19AdaptivePath (Tree)
open V19PathProofTree (selected)
open V19ScheduleProofPlan (pad)
open V19CoherentProofPad (slice)
open private OwfCommit.V19PathProofTree.selected_step from V19PathProofTree

variable {d k c t : ℕ}

def yes (b : Bool) : Operator d := if b then 1 else 0

def scheduled (P : Bits c → Plan Bool d k) := fun x => detect (P x) id

def effect (P : Bits c → Plan Bool d k) (t : ℕ) : Operator d :=
  ((2 : ℝ)^c)⁻¹ • ∑ x, eval (P x) t [] yes

def picked (P : Plan Bool d k) (T : Tree (List (Bits k)) d) :=
  ∑ a : T.Path, (selected (detect P id) T a)ᴴ * selected (detect P id) T a

theorem single (P : Plan Bool d k) (n : ℕ) (h : List (Bits k)) :
    eval P n h yes = picked P (traces (detect P id) n h) := by
  induction n generalizing h with
  | zero =>
    rw [eval,traces,picked]
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
    cases b : P.output h <;> simp [yes,selected,detect,Tree.outcome,Tree.product,b]
  | succ n ih =>
    rw [eval,traces]
    simp only [detect]
    cases hw : P.word h with
    | none => exact ih _
    | some W =>
      rw [picked]
      let T := fun i : Fin (2^W.env) =>
        traces (detect P id) n (h ++ [pad k ((basis W.env).symm i)])
      change (∑ _ : Fin (2^W.env), _) = ∑ _ : (i : Fin (2^W.env)) × (T i).Path, _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih,picked,Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [OwfCommit.V19PathProofTree.selected_step,Matrix.conjTranspose_mul,Matrix.mul_assoc,
        slice,detect]

theorem scale (A : Operator d) (c : ℕ) :
    ((invSqrtTwo^c : ℂ) • A)ᴴ * ((invSqrtTwo^c : ℂ) • A) =
      ((2 : ℝ)^c)⁻¹ • (Aᴴ * A) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    V19AdaptiveFairDraw.amplitude_square,Complex.coe_smul]

theorem mass (P : Bits c → Plan Bool d k) (t : ℕ) :
    (∑ p : Path (scheduled P) t, (success p)ᴴ * success p) = effect P t := by
  rw [Fintype.sum_sigma,effect,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [single,picked,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact scale _ c

end
end OwfCommit.V19GuessProofPaths
