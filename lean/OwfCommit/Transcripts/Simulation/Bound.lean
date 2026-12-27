import OwfCommit.Simulation.SampledHonest

/-!
# A common statistical bound for all finite logs

The statistical estimate of the ideal, finite-dimensional rewind does not
depend on the verifier or its workspace size. This is a channel statement.
It does not supply an efficient implementation of an arbitrary dilation.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction VerifiedSimulation VerifierSimulation SequentialSoundness
open Filter Matrix
open scoped ENNReal ComplexOrder
noncomputable section
set_option maxHeartbeats 600000

variable {P : BitProtocol}

private theorem graph_distance {V : ViewModel} (L : GraphSimulation.Simulation V P)
    (A : V.Verifier) (n : ℕ) (X : TrueInput) {M : ℕ}
    (cap : X.vertices ≤ M) {e : ℝ} (he : 0 ≤ e)
    (hide : ∀ R, (ClassicalInteraction.views P n R).traceDistance ≤ ENNReal.ofReal e) :
    (V.views P A (L.compile A) n X).traceDistance ≤
      ENNReal.ofReal ((logSquaredRounds n : ℝ) *
        (7 * (((M^2 : ℕ) : ℝ) * e + MatrixGuess.samplerError n))) := by
  have hp : 0 < MatrixGuess.entries X.vertices := by
    rw [MatrixGuess.entries,ProtocolCost.edgeOrder_length,ProtocolCost.card_edges]
    exact Nat.choose_pos (by have := X.validCycle.1; omega)
  have hc : MatrixGuess.entries X.vertices ≤ M^2 :=
    (ProtocolCost.edgeOrder_length _).le.trans ((ProtocolCost.card_edges_le _).trans
      (Nat.pow_le_pow_left cap 2))
  let cert : SimulationBounds.Rounds P n (M^2) (logSquaredRounds n)
      (V.views P A (L.compile A) n X) (MatrixGuess.samplerError n) :=
    ⟨fun T ht ht' => by
      obtain ⟨s,eq,h⟩ := L.gates A n X T ht ht'
      exact ⟨s,eq,fun j hj => (h j hj).map (fun U => U.toRound hp hc)⟩⟩
  exact cert.distance_le he (MatrixGuess.samplerError_nonneg n) hide

private theorem sampled_distance (A : NativePrograms) (D : A.FaithfulDilation)
    (V : A.Verifier) (n : ℕ) (X : TrueInput) {M : ℕ}
    (cap : X.vertices ≤ M) {e : ℝ} (he : 0 ≤ e)
    (hide : ∀ R, (ClassicalInteraction.views P n R).traceDistance ≤ ENNReal.ofReal e) :
    ((SampledHonest.programsWith A D).schedule.model.views P V V n X).traceDistance ≤
      SampledHonest.honestError n +
        ENNReal.ofReal ((logSquaredRounds n : ℝ) *
          (7 * (((M^2 : ℕ) : ℝ) * e + MatrixGuess.samplerError n))) := by
  let actual := (SampledHonest.programsWith A D).schedule.model.views P V V n X
  let ideal := (A.programsWith D).schedule.model.views P V V n X
  have hi : ideal.traceDistance ≤ ENNReal.ofReal ((logSquaredRounds n : ℝ) *
      (7 * (((M^2 : ℕ) : ℝ) * e + MatrixGuess.samplerError n))) :=
    graph_distance (A.implementationWith D P).toSimulation V n X cap he hide
  apply actual.traceDistance_le_of_all_effects
  intro T ht hc
  change Operator (X.privateDim*X.referenceDim) at T
  have hs := SampledHonest.real_view_gap A D P V n X T ht hc
  have hi' := (ideal.effectGap_abs_le_traceDistance T ht hc).trans hi
  rw [ideal.effectGap_eq_acceptanceDifference T] at hi'
  rw [actual.effectGap_eq_acceptanceDifference T]
  let score (ρ : Operator (X.privateDim*X.referenceDim)) := (T * ρ).trace.re
  change ENNReal.ofReal |score (actual.state false) - score (ideal.state true)| ≤ _
  apply (ENNReal.ofReal_le_ofReal
    (abs_sub_le _ (score (ideal.state false)) _)).trans
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (ENNReal.ofReal_le_ofReal hs) hi'

/-- One error function works simultaneously for all finite-dimensional
wire verifiers, all classical monitor sizes and all faithful dilations.
The number of graph vertices is the only public size needed here. -/
theorem uniform_bound {B : SenderSemantics} (hide : StatisticallyHiding B.execution P)
    (C k : ℕ) : ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ (A : NativePrograms) (D : A.FaithfulDilation) (V : A.Verifier)
        (n : ℕ) (X : TrueInput), X.vertices ≤ C * (n+1)^k →
        ((SampledHonest.programsWith A D).schedule.model.views P V V n X).traceDistance ≤ ε n := by
  obtain ⟨e,small,bound⟩ := hide
  let M (n : ℕ) := C*(n+1)^k
  let δ (n : ℕ) := ((M n ^ 2 : ℕ) : ℝ≥0∞) * e n + ENNReal.ofReal (MatrixGuess.samplerError n)
  let ε (n : ℕ) := if e n = ⊤ then ⊤ else SampledHonest.honestError n +
    ((logSquaredRounds n : ℝ≥0∞) * 7) * δ n
  refine ⟨ε,?_,?_⟩
  · have hδ : Negligible δ := by
      apply negligible_of_eventual_upper_bound
        ((negligible_shifted_pow_mul small (2*(k+1))).add MatrixGuess.samplerError_negligible)
      filter_upwards [eventually_ge_atTop C] with n hn
      have cap : M n ^ 2 ≤ (n+1)^(2*(k+1)) := calc
        _ ≤ ((n+1)*(n+1)^k)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = _ := by rw [mul_comm (n+1),← pow_succ,← pow_mul,Nat.mul_comm (k+1)]
      have cap' : ((M n ^ 2 : ℕ) : ℝ≥0∞) ≤ (↑(n+1) : ℝ≥0∞)^(2*(k+1)) := by exact_mod_cast cap
      exact add_le_add (mul_le_mul_left cap' _) le_rfl
    have hfin : ∀ᶠ n in atTop, e n < 1 := by
      simpa only [pow_zero] using (negligible_iff_eventually_lt_inv_pow.mp small) 0
    apply negligible_of_eventual_upper_bound
      (SampledHonest.honestError_negligible.add (negligible_shifted_pow_mul hδ 3))
    filter_upwards [hfin,eventually_ge_atTop (6 : ℕ)] with n hn hn6
    have cap : logSquaredRounds n * 7 ≤ (n+1)^3 := calc
      _ ≤ (n+1)^2 * (n+1) := Nat.mul_le_mul (logSquaredRounds_le n) (by omega)
      _ = _ := (pow_succ _ _).symm
    have cap' : (logSquaredRounds n : ℝ≥0∞) * 7 ≤ (↑(n+1) : ℝ≥0∞)^3 := by exact_mod_cast cap
    rw [show ε n = _ from ite_eq_right (hn.trans_le le_top).ne]
    exact add_le_add le_rfl (mul_le_mul_left cap' _)
  · intro A D V n X hx
    by_cases h : e n = ⊤
    · simp [ε,h]
    have he := ENNReal.ofReal_toReal h
    have hh (R : QuantumReceiver) :
        (ClassicalInteraction.views P n R).traceDistance ≤ ENNReal.ofReal (e n).toReal :=
      (bound n R).trans_eq he.symm
    have result := sampled_distance A D V n X (M := M n) hx ENNReal.toReal_nonneg hh
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by norm_num : 0 ≤ (7 : ℝ)),
      ENNReal.ofReal_add (by positivity) (MatrixGuess.samplerError_nonneg n),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, he] at result
    simpa only [ε,ite_eq_right h,δ,mul_assoc] using result

end
end OwfCommit.TranscriptBridge
