import V19GuessProofPaths
import V19ResponderProofLocal
import V19GuessEffect

/-! Operator linearity of the measured schedule, including complement, abort and Hermitian-part identities. -/
namespace OwfCommit.V19GuessProofLinear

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

open V19GuessProofPaths (yes effect)
open V19CoherentProofPad (slice)
open private OwfCommit.V19GuessEffect.hermitianPart from V19GuessEffect

variable {X : Type} {d k c : ℕ} (P : Plan X d k) (t : ℕ) (h : List (Bits k))

theorem add (F G : X → Operator d) :
    eval P t h (fun x => F x + G x) = eval P t h F + eval P t h G := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [eval]
    cases P.word h <;>
      simp only [ih,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]

theorem scale (z : ℝ) (F : X → Operator d) :
    eval P t h (fun x => z • F x) = z • eval P t h F := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [eval]
    cases P.word h <;>
      simp only [ih,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem sub (F G : X → Operator d) :
    eval P t h (fun x => F x - G x) = eval P t h F - eval P t h G := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [eval]
    cases P.word h <;>
      simp only [ih,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

theorem star (F : X → Operator d) (self : ∀ x, (F x)ᴴ = F x) :
    (eval P t h F)ᴴ = eval P t h F := by
  induction t generalizing h with
  | zero => exact self _
  | succ t ih =>
    rw [eval]
    cases P.word h <;>
      simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc,ih]

theorem hermitian (Q : Bits c → Plan Bool d k) :
    (effect Q t)ᴴ = effect Q t := by
  simp only [effect,Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => star _ t [] yes (by intro b; cases b <;> simp [yes])

theorem close (Q : Bits c → Plan Bool d k) (E : Operator d) (eq : effect Q t = E) :
    effect Q t = OwfCommit.V19GuessEffect.hermitianPart E := by
  subst E
  unfold OwfCommit.V19GuessEffect.hermitianPart
  rw [hermitian,← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem one : eval P t h (fun _ => 1) = 1 := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [eval]
    cases P.word h with
    | none => exact ih _
    | some W =>
      simp only [ih,Matrix.mul_one]
      exact W.discard.complete

theorem flip (Q : Plan Bool d k) :
    eval (V19ResponderProofLocal.map Q (!·)) t h yes = 1 - eval Q t h yes := by
  rw [V19ResponderProofLocal.eval_map]
  have e : yes (d := d) ∘ (!·) = fun b => 1 - yes b := by
    funext b
    cases b <;> simp [yes]
  rw [e,sub,one]

end
end OwfCommit.V19GuessProofLinear
