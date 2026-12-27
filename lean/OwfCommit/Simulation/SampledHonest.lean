import OwfCommit.Simulation.VerifiedSimulation

/-!
# Bounded honest permutation sampling

The exact relabeling distribution is an intermediate experiment. The
actual honest view uses the same bounded fair-bit sampler as the simulator.
One sampled permutation is shared by both honest challenge continuations.
-/

namespace OwfCommit.SampledHonest

open ClassicalInteraction Filter HamiltonianProtocol Matrix RepeatedChannels
open SequentialSoundness SequentialVerifier VerifiedSimulation VerifierSimulation
open scoped ComplexOrder ENNReal

noncomputable section

/-- Run the honest round using the bounded relabeling sampler. -/
def realRound (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (n h : ℕ)
    (graph : Graph h) (C : Cycle h) (d : ℕ) (i : Fin (logSquaredRounds n)) : Instrument Unit d := by
  letI : Decidable (Contains graph C) := by unfold Contains; infer_instance
  exact if valid : IsCycle C ∧ Contains graph C then
    ((A.round V P n h graph d i).replies graph).sampledHonestInstrument graph C valid.1 valid.2
    else SequentialVerifier.identity d

/-- Both views are the actual scheduled private instruments. Only the
honest round of the intermediate exact-sampler schedule is replaced. -/
def programsWith (A : NativePrograms) (D : A.FaithfulDilation) : VerifiedSimulation.Programs :=
  { A.programsWith D with realRound := realRound A }

private def pairs (A : NativePrograms) (P : BitProtocol) (V : A.Verifier) (n : ℕ)
    (X : TrueInput) : List (PrivatePair X.privateDim) :=
  List.ofFn fun i =>
    (A.exactRealRound V P n X.vertices X.graph X.witness X.privateDim i,
      realRound A V P n X.vertices X.graph X.witness X.privateDim i)

/-- Real branches of the comparison experiment use exact permutations,
while its alternate branches use bounded permutations. -/
private def compare (A : NativePrograms) (P : BitProtocol) (V : A.Verifier) (n : ℕ)
    (X : TrueInput) : Experiment (X.privateDim * X.referenceDim) :=
  Experiment.ofInstruments X (pairs A P V n X)

private theorem compare_length (A : NativePrograms) (P : BitProtocol) (V : A.Verifier) (n : ℕ)
    (X : TrueInput) : (compare A P V n X).length = logSquaredRounds n := by
  simp [compare, pairs, Experiment.ofInstruments, Experiment.length]

private theorem compare_exact (A : NativePrograms) (D : A.FaithfulDilation) (P : BitProtocol)
    (V : A.Verifier) (n : ℕ) (X : TrueInput) :
    (compare A P V n X).views.state false = ((A.programsWith D).schedule.model.views P V V n X).state false := by
  let L := pairs A P V n X
  change run (·.select false) (L.map (PrivatePair.lift X.referenceDim)) (jointToOperator X.initial) =
    jointToOperator ((sequence (List.ofFn (A.exactRealRound V P n
      X.vertices X.graph X.witness X.privateDim))).branch () X.initial)
  have hmap : L.map Prod.fst = List.ofFn (A.exactRealRound V P n X.vertices X.graph X.witness X.privateDim) := by
    simp [L, pairs, Function.comp_def]
  rw [← hmap]
  exact (SequentialVerifier.sequence_branch L false X.initial).symm

private theorem compare_sampled (A : NativePrograms) (D : A.FaithfulDilation) (P : BitProtocol)
    (V : A.Verifier) (n : ℕ) (X : TrueInput) :
    (compare A P V n X).views.state true = ((programsWith A D).schedule.model.views P V V n X).state false := by
  let L := pairs A P V n X
  change run (·.select true) (L.map (PrivatePair.lift X.referenceDim)) (jointToOperator X.initial) =
    jointToOperator ((sequence (List.ofFn (realRound A V P n
      X.vertices X.graph X.witness X.privateDim))).branch () X.initial)
  have hmap : L.map Prod.snd = List.ofFn (realRound A V P n X.vertices X.graph X.witness X.privateDim) := by
    simp [L, pairs, Function.comp_def]
  rw [← hmap]
  exact (SequentialVerifier.sequence_branch L true X.initial).symm

private theorem round_bound (A : NativePrograms) (P : BitProtocol) (V : A.Verifier) (n : ℕ)
    (X : TrueInput) (i : ℕ) (hi : i < (compare A P V n X).length)
    (T : Operator (X.privateDim * X.referenceDim)) (hT : T.PosSemidef) (hc : (1-T).PosSemidef) :
    |(compare A P V n X).roundScore i hi T false - (compare A P V n X).roundScore i hi T true| ≤
      (1/2 : ℝ)^n := by
  let E := compare A P V n X
  let d := X.privateDim
  let r := X.referenceDim
  let j : Fin (logSquaredRounds n) := ⟨i, compare_length A P V n X ▸ hi⟩
  let I := A.exactRealRound V P n X.vertices X.graph X.witness d j
  let J := realRound A V P n X.vertices X.graph X.witness d j
  have hpair : E.rounds[i]'hi = PrivatePair.lift r (I, J) := by
    simp [E, compare, pairs, Experiment.ofInstruments, j, d, r, I, J]
  let ρ := E.prefixState i
  let ρ' := asDensity ρ (E.prefixState_pos i) (E.prefixState_trace i)
  change |E.roundScore i hi T false - E.roundScore i hi T true| ≤ _
  unfold Experiment.roundScore
  rw [hpair]
  change |(T * (liftPrivate (ofInstrument I) r).apply ρ).trace.re -
    (T * (liftPrivate (ofInstrument J) r).apply ρ).trace.re| ≤ _
  have hflat : jointToOperator ρ'.matrix = ρ := flatten_asDensity ..
  rw [← hflat, liftPrivate_apply_instrument, liftPrivate_apply_instrument, abs_sub_comm]
  dsimp only [I, J]
  unfold realRound NativePrograms.exactRealRound
  rw [dite_eq_left ⟨X.validCycle, X.containsCycle⟩, dite_eq_left ⟨X.validCycle, X.containsCycle⟩]
  exact ((A.round V P n X.vertices X.graph d j).replies X.graph).sampledHonest_gap
    X.graph X.witness X.validCycle X.containsCycle
    ⟨_, CycleOrdering.chooseOrder_eq X.vertices X.witness X.validCycle⟩ ρ' T hT hc

private theorem sum_of_round_bounds {d : ℕ} (E : Experiment d) (T : Operator d)
    (hT : T.PosSemidef) (hc : (1-T).PosSemidef) {δ : ℝ}
    (localBound : ∀ (i : ℕ) (hi : i < E.length) (U : Operator d),
      U.PosSemidef → (1-U).PosSemidef →
      |E.roundScore i hi U false - E.roundScore i hi U true| ≤ δ) :
    |E.views.effectGap T| ≤ (E.length : ℝ) * δ := by
  rw [E.effectGap_eq]
  suffices ∀ i ≤ E.length, |E.score T 0 - E.score T i| ≤ (i : ℝ) * δ from this _ le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hil : i < E.length := Nat.lt_of_succ_le hi
    have hp := ih hil.le
    have hn := localBound i hil (E.suffixEffect i T) (E.suffixEffect_pos i hT)
      (E.suffixEffect_complement_pos i hc)
    have hstep : |E.score T i - E.score T (i+1)| ≤ δ := by
      rw [E.adjacent_gap T i hil]
      exact hn
    have sum := abs_sub_le (E.score T 0) (E.score T i) (E.score T (i+1))
    push_cast
    linarith only [sum, hstep, hp]

/-- Accumulated tested error of the actual honest view relative to its
exact-sampling comparison, with the reference included in the test. -/
theorem real_view_gap (A : NativePrograms) (D : A.FaithfulDilation) (P : BitProtocol)
    (V : A.Verifier) (n : ℕ) (X : TrueInput) (T : Operator (X.privateDim*X.referenceDim))
    (hT : T.PosSemidef) (hc : (1-T).PosSemidef) :
    |(T * (show Operator (X.privateDim*X.referenceDim) from
        ((programsWith A D).schedule.model.views P V V n X).state false)).trace.re -
      (T * (show Operator (X.privateDim*X.referenceDim) from
        ((A.programsWith D).schedule.model.views P V V n X).state false)).trace.re| ≤
          (logSquaredRounds n : ℝ) * (1/2 : ℝ)^n := by
  have h := sum_of_round_bounds (compare A P V n X) T hT hc (round_bound A P V n X)
  rw [ReceiverViews.effectGap_eq_acceptanceDifference, compare_exact A D, compare_sampled A D,
    compare_length, abs_sub_comm] at h
  exact h

/-- The negligible contribution of bounded honest relabeling over all rounds. -/
def honestError (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((logSquaredRounds n : ℝ) * (1/2 : ℝ)^n)

theorem honestError_negligible : Negligible honestError := by
  have h := half_pow_negligible_linear (rounds := id) (Filter.Eventually.of_forall fun _ => le_rfl)
  apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul h 2)
  apply Filter.Eventually.of_forall
  intro n
  rw [honestError, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hrounds : (logSquaredRounds n : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞)^2 := by
    exact_mod_cast logSquaredRounds_le n
  exact mul_le_mul_left hrounds _

/-- The compiled simulator is statistically close to the actual bounded
honest view, uniformly for each polynomial bound on graph size. -/
theorem compiled_secure (A : NativePrograms) (D : A.FaithfulDilation) {P : BitProtocol}
    {B : SenderSemantics} (hHide : StatisticallyHiding B.execution P) :
    ∀ (V : A.Verifier) (c l : ℕ), ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ n (X : TrueInput), X.vertices ≤ c * (n+1)^l →
        ((programsWith A D).schedule.model.views P V ((programsWith A D).compile V) n X).traceDistance ≤ ε n := by
  intro V c l
  let exactSimulation := (A.implementationWith D P).toSimulation.toRealization
  obtain ⟨ε, hε, hdist⟩ := exactSimulation.compiled_secure hHide V c l
  refine ⟨fun n => honestError n + ε n, honestError_negligible.add hε, ?_⟩
  intro n X hX
  let actual := (programsWith A D).schedule.model.views P V V n X
  let ideal := (A.programsWith D).schedule.model.views P V V n X
  change actual.traceDistance ≤ _
  apply actual.traceDistance_le_of_all_effects
  intro T ht hc
  change Operator (X.privateDim * X.referenceDim) at T
  have hlocal := real_view_gap A D P V n X T ht hc
  have hideal := (ideal.effectGap_abs_le_traceDistance T ht hc).trans (hdist n X hX)
  let score (ρ : Operator (X.privateDim*X.referenceDim)) := (T * ρ).trace.re
  have hh : actual.state true = ideal.state true := rfl
  have actualGap : actual.effectGap T = score (actual.state false) - score (ideal.state true) :=
    (actual.effectGap_eq_acceptanceDifference T).trans
      (congrArg (fun σ => score (actual.state false) - score σ) hh)
  have idealGap : ideal.effectGap T = score (ideal.state false) - score (ideal.state true) :=
    ideal.effectGap_eq_acceptanceDifference T
  calc
    _ = ENNReal.ofReal |score (actual.state false) - score (ideal.state true)| :=
      congrArg (fun z : ℝ => ENNReal.ofReal |z|) actualGap
    _ ≤ ENNReal.ofReal (|score (actual.state false) - score (ideal.state false)| +
        |score (ideal.state false) - score (ideal.state true)|) :=
      ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ENNReal.ofReal |score (actual.state false) - score (ideal.state false)| +
        ENNReal.ofReal |ideal.effectGap T| := by
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact congrArg (fun z : ℝ => ENNReal.ofReal |score (actual.state false) - score (ideal.state false)| +
        ENNReal.ofReal |z|) idealGap.symm
    _ ≤ honestError n + ε n := add_le_add (ENNReal.ofReal_le_ofReal hlocal) hideal

theorem secure (A : NativePrograms) (D : A.FaithfulDilation) {P : BitProtocol}
    {B : SenderSemantics} (hHide : StatisticallyHiding B.execution P) :
    (programsWith A D).schedule.model.StatisticalSimulation P :=
  fun V => ⟨(programsWith A D).compile V, compiled_secure A D hHide V⟩

end
end OwfCommit.SampledHonest
