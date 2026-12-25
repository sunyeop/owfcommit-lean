import V19FlowProofBasis
import V19FlowProofPaths

/-! Exact distribution of an arbitrary function of the fine measurement history and initial coins. -/
namespace OwfCommit.V19FlowProofBorn

open ClassicalInteraction Matrix V19FiniteGateSet
open V19ScheduleProofPlan (pad)
open V19CoherentProofPad (slice)
open scoped Classical
open V19FlowProofPlan (Plan detect probability)
open V19PathProofTree (traces)
open V19AdaptivePath (Tree)
open V19PathProofColumns (Path amplitude history)
open scoped ComplexConjugate
open SimulatorCost
open V19PathProofSpec (Realization finish start)
open V19PathProofColumns (index forward)
open V19UniformInverter (born born_apply zeroBasis)
open V19CoherentProofPad (zeros zero)
open scoped ENNReal
open V19FlowProofPaths (silent row)
open V19FlowProofBasis (points taken)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α : Type} {d c k t : ℕ} [NeZero d] {W : V19PhysicalWorkspace.Program d}
    (P : Bits c → Plan α d k)

def scheduled := fun x => silent (P x)

theorem amplitude_sq (c : ℕ) (z : ℂ) :
    ‖invSqrtTwo^c * z‖^2 = ((2 : ℝ)^c)⁻¹ * ‖z‖^2 := by
  have e := congrArg Complex.re (V19AdaptiveFairDraw.amplitude_square c)
  simp only [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re] at e
  rw [norm_mul,mul_pow,e]

theorem observe (R : Realization W (scheduled P) t) (read : Fin (2^W.q) → α)
    (good : ∀ (x : Bits c) (h : List (Bits k)), h.length = t → ∀ i : Fin d,
      read (finish W (R.labels x h) i) = (P x).output h) (y : α) :
    ((born W.forward).map read y).toReal =
      ((2 : ℝ)^c)⁻¹ * ∑ x, V19FlowProofPlan.probability (P x) t y 0 := by
  rw [taken R,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [V19FlowProofPaths.row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let p : Path (scheduled P) t := ⟨x,a⟩
  have law (i : Fin d) : read (points R (p,i)) = (P x).output (history p) :=
    good x _ (V19PathProofColumns.length_history p) i
  change (∑ i : Fin d, if read (points R (p,i)) = y then ‖amplitude p i 0‖^2 else 0) =
      _ * (if (P x).output (history p) = y then ∑ i, ‖(traces (silent (P x)) t []).product a i 0‖^2 else 0)
  by_cases ok : (P x).output (history p) = y
  · simp only [law,ok,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact amplitude_sq c _
  · simp only [law,ok,ite_false,Finset.sum_const_zero,mul_zero]

end

end OwfCommit.V19FlowProofBorn
