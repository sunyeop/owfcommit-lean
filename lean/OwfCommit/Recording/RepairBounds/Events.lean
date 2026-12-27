import OwfCommit.Recording.RepairBounds.Selection
import OwfCommit.Recording.Roots.RootPrefixCalibration

/-! Turn the sequential estimate tail into a bound for all positive
matrices. On the selected intermediate labels the triangle inequality
puts every final discrepancy inside the original repeat event. -/
namespace OwfCommit.RepairBoundEvents

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate ExtractionBoundMass CHVPublicSchedule
open SourceRootReadout SourceStopExecution InstrumentComposition
open RepairBoundPlanes RepairBoundGentle UniformEstimateRepair CMSZCompletion
open PublicRepairSchedule (η δ)
open EstimateConcentrationRestore (score_sum_state)
open RepairBoundSelection
open private OwfCommit.HeavySourceEstimate.law_real from OwfCommit.Recording.HeavySources.SourceEstimate
open RootPrefixCalibration (normalize normalize_weight)
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {X : Type} [Fintype X] (I : Instrument X d)

def event (bad : X → Prop) : Operator d := ∑ x, if bad x then before I x 1 else 0

theorem event_score (bad : X → Prop) (σ : Operator d) :
    score (event I bad) σ = ∑ x, if bad x then (branchOperator I x σ).trace.re else 0 := by
  rw [event,score_sum]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp only [before_score,score_one,score_zero]

theorem event_test (bad : X → Prop) : Test (event I bad) := by
  intro σ pos
  rw [event_score]
  constructor
  · apply Finset.sum_nonneg
    intro x _
    split
    · exact trace_pos (branch_psd _ _ pos)
    · exact le_rfl
  · conv_rhs => rw [← branch_mass I σ]
    apply Finset.sum_le_sum
    intro x _
    split
    · exact le_rfl
    · exact trace_pos (branch_psd _ _ pos)

theorem event_law (bad : X → Prop) (ρ : State d) :
    eventProb (Quantum.law I ρ) bad = score (event I bad) ρ.density := by
  rw [event_score]
  simp only [eventProb,OwfCommit.HeavySourceEstimate.law_real]

theorem event_mono {p q : X → Prop} (imp : ∀ x, p x → q x) {σ : Operator d}
    (pos : σ.PosSemidef) : score (event I p) σ ≤ score (event I q) σ := by
  rw [event_score,event_score]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : p x
  · rw [ite_eq_left h,ite_eq_left (imp x h)]
  · rw [ite_eq_right h]
    split
    · exact trace_pos (branch_psd _ _ pos)
    · exact le_rfl

theorem extend {A : Operator d} {a : ℝ} (h : ∀ ρ : State d, score A ρ.density ≤ a)
    {σ : Operator d} (pos : σ.PosSemidef) : score A σ ≤ a * σ.trace.re := by
  rcases (trace_pos pos).eq_or_lt with hz | hp
  · have hzero : σ = 0 := pos.trace_eq_zero_iff.mp
      (Complex.ext hz.symm (Complex.nonneg_iff.mp pos.trace_nonneg).2.symm)
    simp [hzero,score]
  · have h' := mul_le_mul_of_nonneg_left (h (normalize σ pos hp)) hp.le
    rwa [← score_scale,normalize_weight,mul_comm _ a] at h'

variable (v : X → ℝ)

def far (a : ℝ) (x : X) : Operator d := event I (fun y => a < |v x - v y|)
def near (a : ℝ) (x y : X) : Bool := decide (|v y - v x| ≤ a/2)
def repeatEffect (a : ℝ) : Operator d := ∑ x, before I x (far I v (a/2) x)
def observedFar (a : ℝ) (x : X) : Operator (space I) := (forget I).pullback (far I v a x)

theorem observed_score (a : ℝ) (x : X) (σ : Operator (space I)) :
    score (observedFar I v a x) σ = score (far I v a x) ((forget I).apply σ) :=
  congrArg Complex.re ((forget I).trace_dual _ _).symm

theorem observed_test (a : ℝ) (x : X) : Test (observedFar I v a x) := by
  intro σ pos
  rw [observed_score]
  have h := event_test I (fun y => a < |v x - v y|) _ ((forget I).apply_pos pos)
  rwa [OutputChannel.Channel.trace_apply] at h

theorem triangle {a : ℝ} {x y : X} (good : near v a x y = true) {σ : Operator d}
    (pos : σ.PosSemidef) :
    score (far I v a x) σ ≤ score (far I v (a/2) y) σ := by
  simp only [near,decide_eq_true_eq] at good
  apply event_mono I _ pos
  intro z bad
  have h := abs_sub_le (v x) (v y) (v z)
  rw [abs_sub_comm (v x) (v y)] at h
  linarith only [bad,good,h]

theorem restriction (a : ℝ) (x : X) {σ : Operator d} (pos : σ.PosSemidef) :
    score (observedFar I v a x)
      (push (labelTest I (near v a x)).op (load I σ)) ≤ score (repeatEffect I v a) σ := by
  rw [observed_score,select,score_sum_state,repeatEffect,score_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [before_score]
  split
  next eq => exact triangle I v eq (branch_psd I y pos)
  next =>
    have zero (A : Operator d) : score A 0 = 0 := by simp [score]
    rw [zero]
    exact (event_test I _ _ (branch_psd I y pos)).1

theorem rejected (a : ℝ) (x : X) (σ : Operator d) :
    (push ((labelTest I (near v a x)).outcome false) (load I σ)).trace.re =
      score (far I v (a/2) x) σ := by
  rw [leave_mass,far,event_score]
  apply Finset.sum_congr rfl
  intro y _
  simp only [near,decide_eq_true_eq,abs_sub_comm (v y) (v x)]
  split <;> split <;> first | rfl | linarith

end
end OwfCommit.RepairBoundEvents
