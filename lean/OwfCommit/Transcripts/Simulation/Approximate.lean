import OwfCommit.Transcripts.Simulation.Compact
import OwfCommit.Transcripts.Simulation.Prediction
import OwfCommit.Arguments.Soundness.ChallengeSoundness

/-!
# Simulation by predicting the external record from retained memory

The predictor need not be perfect. For real prediction error `e` the
original retained-state simulator incurs at most an extra `2 * sqrt e`
in trace distance after also returning the predicted field.
-/
namespace OwfCommit.TranscriptBridge
open Matrix ClassicalInteraction VerifiedSimulation RelationExecution
open ArgumentReduction OutputChannel CompiledViews CompactReceiver
open scoped ComplexOrder ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

private theorem loss_negligible (e : ℕ → ℝ) (h : Negligible (fun n => ENNReal.ofReal (e n))) :
    Negligible (fun n => ENNReal.ofReal (2 * Real.sqrt (e n))) := by
  apply ChallengeSoundness.negligible_of_square
  refine ((h.add h).add (h.add h)).congr fun n => ?_
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt',
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left zero_le]
  norm_num
  ring

variable {K R} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, Codec (Hs n)) (L : ∀ n, Incoming (Hs n) (Ms n))
  (N : CompactVerifier.Programs Hs Ms)
  (rounds : SZKApproximateRepeats.RoundFamily (N.toWire F L))
  (P : BitProtocol) (V : N.Verifier) (n : ℕ) (X : TrueSample R)
  {m : ℕ} (δ : Update m) (a : Fin m) (label : Fin X.privateDim → Fin m)

local notation "A₀" => N.toWire F L
local notation "W₀" => model D (N.approxSchedule F L rounds).model
local notation "v₀" => (W₀).views P V V n X
local notation "w₀" => sourceViews D A₀ V P n X δ a
local notation "C₀" => withReference (RetainedView.record label) X.referenceDim

/-- Compare the real execution with an external log against the retained
simulator followed by a measurement predicting the log. -/
def predictedViews : ReceiverViews where
  dim := (X.privateDim*m)*X.referenceDim
  state
    | false => (w₀).state false
    | true => (C₀).apply ((v₀).state true)
  positive
    | false => (w₀).positive false
    | true => (C₀).apply_pos ((v₀).positive true)
  normalized
    | false => (w₀).normalized false
    | true => ((C₀).trace_apply _).trans ((v₀).normalized true)

/-- If the prediction fails with probability at most `e` in the real
experiment, the joint trace distance increases by at most `2 * sqrt e`
over the error of the retained simulator. -/
theorem predicted_distance {e : ℝ}
    (small : predictionError label (sourceReal D A₀ V P n X δ a) ≤ e) :
    (predictedViews D F L N rounds P V n X δ a label).traceDistance ≤
      (v₀).traceDistance + ENNReal.ofReal (2 * Real.sqrt e) := by
  let u := predictedViews D F L N rounds P V n X δ a label
  let t := Channel.mapViews v₀ C₀
  let σ := sourceReal D A₀ V P n X δ a
  have real : jointToOperator σ = (w₀).state false := (source_real ..).symm
  have pos : (jointToOperator σ).PosSemidef := real.symm ▸ (w₀).positive false
  have norm : (jointToOperator σ).trace = 1 := real.symm ▸ (w₀).normalized false
  obtain ⟨T,ht,hc,_,gap⟩ := u.exists_effect_traceDistance
  change Operator ((X.privateDim*m)*X.referenceDim) at T
  have g := test_prediction label σ (returned_classical _) pos norm ht hc small
  rw [real, compact_marginal D F L N rounds P V n X δ a] at g
  have h : u.effectGap T ≤ |t.effectGap T| + 2 * Real.sqrt e := by
    rw [u.effectGap_eq_acceptanceDifference, t.effectGap_eq_acceptanceDifference]
    refine le_trans ?_ (add_le_add_left (le_abs_self _) _)
    change (T * (show Operator ((X.privateDim*m)*X.referenceDim) from (w₀).state false)).trace.re -
      (T * (C₀).apply ((v₀).state true)).trace.re ≤
      (T * (C₀).apply ((v₀).state false)).trace.re -
      (T * (C₀).apply ((v₀).state true)).trace.re + 2 * Real.sqrt e
    linarith only [g]
  rw [gap]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  exact add_le_add_left ((t.effectGap_abs_le_traceDistance T ht hc).trans
    (Channel.traceDistance_mapViews_le v₀ C₀)) _

/-- A common negligible bound covers every real predictor satisfying
the same error budget. No prediction assumption on the simulator is used. -/
theorem approximate_bound
    (secure : SourceSimulator.SecureWith (R := R) W₀ P id) (C k : ℕ)
    (e : ℕ → ℝ) (small : Negligible (fun n => ENNReal.ofReal (e n))) :
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      ∀ m (δ : Update m) (a : Fin m) (label : Fin X.privateDim → Fin m),
        predictionError label (sourceReal D A₀ V P n X δ a) ≤ e n →
        (predictedViews D F L N rounds P V n X δ a label).traceDistance ≤ ε n := by
  obtain ⟨ε,negl,h⟩ := secure V C k
  exact ⟨_,negl.add (loss_negligible e small),fun n X hx _ δ a label good =>
    (predicted_distance D F L N rounds P V n X δ a label good).trans
      (add_le_add_left (h n X hx) _)⟩

end
end OwfCommit.TranscriptBridge
