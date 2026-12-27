import OwfCommit.Simulation.SampledHonest
import OwfCommit.Simulation.SourceSimulator

/-! Replace the exact private rewind round by its implemented channel. Each
hybrid uses the actual approximate prefix and pulls the final effect through
the common exact suffix, leaving arbitrary reference systems untouched. -/
namespace OwfCommit.SZKApproximateRepeats

open ClassicalInteraction HamiltonianProtocol Matrix RepeatedChannels SequentialSoundness
open SequentialVerifier VerifiedSimulation VerifierSimulation
open scoped ComplexOrder ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 350000

abbrev RoundFamily (N : NativePrograms) :=
  N.Verifier → BitProtocol → (n h : ℕ) → Graph h → (d : ℕ) →
    Fin (logSquaredRounds n) → Instrument Unit d

def schedule (N : NativePrograms) (approx : RoundFamily N) : Schedule where
  Verifier := N.Verifier
  Simulator := N.Verifier
  compile := id
  real := SampledHonest.realRound N
  simulated := approx

/-- A single implemented round's error against every test of the joint
output, for each normalized joint input. -/
def RoundGap {d : ℕ} (ideal actual : Instrument Unit d) (ε : ℝ) : Prop :=
  ∀ (r : ℕ) (ρ T : Operator (d*r)), ρ.PosSemidef → ρ.trace = 1 →
    T.PosSemidef → (1-T).PosSemidef →
    |(T * (liftPrivate (ofInstrument ideal) r).apply ρ).trace.re -
      (T * (liftPrivate (ofInstrument actual) r).apply ρ).trace.re| ≤ ε

variable (N : NativePrograms) (D : N.FaithfulDilation) (approx : RoundFamily N) (P : BitProtocol)

private def comparisonSchedule : Schedule where
  Verifier := N.Verifier
  Simulator := N.Verifier
  compile := id
  real V P n h graph _ d i := (D.round V P n h graph d i).instrument
  simulated := approx

private def comparison (V : N.Verifier) (n : ℕ) (X : TrueInput) :
    Experiment (X.privateDim * X.referenceDim) :=
  ((comparisonSchedule N D approx).programs P).experiment V n X

private theorem comparison_length (V : N.Verifier) (n : ℕ) (X : TrueInput) :
    (comparison N D approx P V n X).length = logSquaredRounds n :=
  ((comparisonSchedule N D approx).programs P).length_experiment V n X

private theorem comparison_ideal (V : N.Verifier) (n : ℕ) (X : TrueInput) :
    (comparison N D approx P V n X).views.state false =
      ((SampledHonest.programsWith N D).schedule.model.views P V V n X).state true :=
  ((comparisonSchedule N D approx).output P V n X false).symm

private theorem comparison_actual (V : N.Verifier) (n : ℕ) (X : TrueInput) :
    (comparison N D approx P V n X).views.state true =
      ((schedule N approx).model.views P V V n X).state true :=
  ((comparisonSchedule N D approx).output P V n X true).symm

private theorem sum_bounds {d : ℕ} (E : Experiment d) (T : Operator d)
    (hT : T.PosSemidef) (hc : (1-T).PosSemidef) (δ : ℕ → ℝ)
    (bound : ∀ (i : ℕ) (hi : i < E.length) (U : Operator d),
      U.PosSemidef → (1-U).PosSemidef →
        |E.roundScore i hi U false - E.roundScore i hi U true| ≤ δ i) :
    |E.views.effectGap T| ≤ ∑ i ∈ Finset.range E.length, δ i := by
  rw [E.effectGap_eq]
  suffices ∀ i ≤ E.length, |E.score T 0 - E.score T i| ≤ ∑ j ∈ Finset.range i, δ j from this _ le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hil : i < E.length := Nat.lt_of_succ_le hi
    rw [Finset.sum_range_succ]
    have step : |E.score T i - E.score T (i+1)| ≤ δ i := by
      rw [E.adjacent_gap T i hil]
      exact bound i hil (E.suffixEffect i T) (E.suffixEffect_pos i hT)
        (E.suffixEffect_complement_pos i hc)
    exact (abs_sub_le _ (E.score T i) _).trans (add_le_add (ih hil.le) step)

/-- The implemented simulated view differs from the exact simulated view by
the sum of the local channel errors. The real view is shared by the models. -/
theorem simulated_gap (V : N.Verifier) (n : ℕ) (X : TrueInput) (δ : ℕ → ℝ)
    (localBound : ∀ i : Fin (logSquaredRounds n),
      RoundGap (D.round V P n X.vertices X.graph X.privateDim i).instrument
        (approx V P n X.vertices X.graph X.privateDim i) (δ i.val))
    (T : Operator (X.privateDim * X.referenceDim)) (hT : T.PosSemidef) (hc : (1-T).PosSemidef) :
    |(T * (show Operator (X.privateDim * X.referenceDim) from
        ((SampledHonest.programsWith N D).schedule.model.views P V V n X).state true)).trace.re -
       (T * (show Operator (X.privateDim * X.referenceDim) from
        ((schedule N approx).model.views P V V n X).state true)).trace.re| ≤
      ∑ i ∈ Finset.range (logSquaredRounds n), δ i := by
  let E := comparison N D approx P V n X
  have locals (i : ℕ) (hi : i < E.length) (U : Operator (X.privateDim*X.referenceDim))
      (hU : U.PosSemidef) (hUc : (1-U).PosSemidef) :
      |E.roundScore i hi U false - E.roundScore i hi U true| ≤ δ i := by
    let j : Fin (logSquaredRounds n) := ⟨i, comparison_length N D approx P V n X ▸ hi⟩
    let I := (D.round V P n X.vertices X.graph X.privateDim j).instrument
    let J := approx V P n X.vertices X.graph X.privateDim j
    have pair : E.rounds[i]'hi = PrivatePair.lift X.referenceDim (I,J) := by
      simp [E, comparison, comparisonSchedule, RepeatedChannels.Programs.experiment,
        Experiment.ofInstruments, Schedule.programs, j, I, J]
    unfold Experiment.roundScore
    rw [pair]
    exact localBound j X.referenceDim (E.prefixState i) U (E.prefixState_pos i)
      (E.prefixState_trace i) hU hUc
  have result := sum_bounds E T hT hc δ locals
  change |(comparison N D approx P V n X).views.effectGap T| ≤
    ∑ i ∈ Finset.range (comparison N D approx P V n X).length, δ i at result
  rw [ReceiverViews.effectGap_eq_acceptanceDifference, comparison_ideal, comparison_actual,
    comparison_length] at result
  exact result

theorem traceDistance_le (V : N.Verifier) (n : ℕ) (X : TrueInput) (δ : ℕ → ℝ)
    (localBound : ∀ i : Fin (logSquaredRounds n),
      RoundGap (D.round V P n X.vertices X.graph X.privateDim i).instrument
        (approx V P n X.vertices X.graph X.privateDim i) (δ i.val)) :
    ((schedule N approx).model.views P V V n X).traceDistance ≤
      ((SampledHonest.programsWith N D).schedule.model.views P V V n X).traceDistance +
        ENNReal.ofReal (∑ i ∈ Finset.range (logSquaredRounds n), δ i) := by
  let actual := (schedule N approx).model.views P V V n X
  let ideal := (SampledHonest.programsWith N D).schedule.model.views P V V n X
  change actual.traceDistance ≤ _
  apply actual.traceDistance_le_of_all_effects
  intro T hT hc
  change Operator (X.privateDim * X.referenceDim) at T
  let score (ρ : Operator (X.privateDim * X.referenceDim)) := (T * ρ).trace.re
  have tested := simulated_gap N D approx P V n X δ localBound T hT hc
  have same : actual.state false = ideal.state false := rfl
  have actualGap : actual.effectGap T = score (ideal.state false) - score (actual.state true) :=
    (actual.effectGap_eq_acceptanceDifference T).trans
      (congrArg (fun ρ => score ρ - score (actual.state true)) same)
  have idealGap : ideal.effectGap T = score (ideal.state false) - score (ideal.state true) :=
    ideal.effectGap_eq_acceptanceDifference T
  calc
    _ = ENNReal.ofReal |score (ideal.state false) - score (actual.state true)| :=
      congrArg (fun z : ℝ => ENNReal.ofReal |z|) actualGap
    _ ≤ ENNReal.ofReal (|score (ideal.state false) - score (ideal.state true)| +
        |score (ideal.state true) - score (actual.state true)|) :=
      ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ENNReal.ofReal |ideal.effectGap T| +
        ENNReal.ofReal |score (ideal.state true) - score (actual.state true)| := by
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact congrArg (fun z : ℝ => ENNReal.ofReal |z| +
        ENNReal.ofReal |score (ideal.state true) - score (actual.state true)|) idealGap.symm
    _ ≤ _ := add_le_add (ideal.effectGap_abs_le_traceDistance T hT hc) (ENNReal.ofReal_le_ofReal tested)

/-- Every polynomial graph-size class has one negligible bound for each
round implementation, uniformly in the private register and reference. -/
def Guarantee : Prop :=
  ∀ (V : N.Verifier) (c l : ℕ), ∃ δ : ℕ → ℝ, Negligible (fun n => ENNReal.ofReal (δ n)) ∧
    ∀ (n : ℕ) (X : TrueInput), X.vertices ≤ c * (n+1)^l → ∀ i : Fin (logSquaredRounds n),
      RoundGap (D.round V P n X.vertices X.graph X.privateDim i).instrument
        (approx V P n X.vertices X.graph X.privateDim i) (δ n)

private theorem error_negligible {δ : ℕ → ℝ} (h : Negligible (fun n => ENNReal.ofReal (δ n))) :
    Negligible (fun n => ENNReal.ofReal ((logSquaredRounds n : ℝ) * δ n)) := by
  apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul h 2)
  apply Filter.Eventually.of_forall
  intro n
  dsimp only
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul_left (by exact_mod_cast logSquaredRounds_le n) _

theorem compiled_secure {B : SenderSemantics} (hide : StatisticallyHiding B.execution P)
    (guarantee : Guarantee N D approx P) :
    ∀ (V : N.Verifier) (c l : ℕ), ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ (n : ℕ) (X : TrueInput), X.vertices ≤ c * (n+1)^l →
        ((schedule N approx).model.views P V V n X).traceDistance ≤ ε n := by
  intro V c l
  obtain ⟨ε, hε, exactBound⟩ := SampledHonest.compiled_secure N D hide V c l
  obtain ⟨δ, hδ, localBound⟩ := guarantee V c l
  refine ⟨fun n => ε n + ENNReal.ofReal ((logSquaredRounds n : ℝ) * δ n),
    hε.add (error_negligible hδ), fun n X hX => ?_⟩
  have error := traceDistance_le N D approx P V n X (fun _ => δ n) (localBound n X hX)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at error
  exact error.trans (add_le_add (exactBound n X hX) le_rfl)

/-- The source program uses the public graph and the same approximate
rounds. The statement-register readout contracts its trace distance. -/
theorem relation_secure {K R} (reduction : ArgumentReduction.WitnessPreservingReduction K R)
    {B : SenderSemantics} (hide : StatisticallyHiding B.execution P) (guarantee : Guarantee N D approx P) :
    SourceSimulator.SecureWith (R := R) (CompiledViews.model reduction (schedule N approx).model) P id :=
  SourceSimulator.of_graph reduction (V := (schedule N approx).model) id
    (compiled_secure N D approx P hide guarantee)

end
end OwfCommit.SZKApproximateRepeats
