import OwfCommit.Simulation.MatchedSimulation
import OwfCommit.Simulation.QuantumRewinding
import OwfCommit.Quantum.QuantumTestDistance

/-!
# Simulation error across repeated rounds

Hiding and permutation sampling bound the bias of a matched guess. One rewind costs at most
seven times this bound. Replacing rounds in turn then gives a trace distance bound linear in
the number of rounds.
-/
namespace OwfCommit.SimulationBounds

open Filter ClassicalInteraction MatchedSimulation QuantumRewinding
open scoped ENNReal InnerProductSpace ComplexOrder
noncomputable section

/-- Branch masses of a single matched test. The bounded permutation
    sampler can perturb its doubled output by at most η. -/
structure Guess (P : BitProtocol) (n m : ℕ) (doubled real η : ℝ) where
  zeroBranch : ℝ
  honestCycle : ℝ
  simulatedCycle : ℝ
  reference : real = zeroBranch + honestCycle
  sampling : |doubled - (zeroBranch + simulatedCycle)| ≤ η
  hybrids : MatrixHybrids P n m honestCycle simulatedCycle

theorem Guess.bound {P n m d r η} (G : Guess P n m d r η)
    {ε : ℝ} (hε : 0 ≤ ε) (hide : ∀ R, (views P n R).traceDistance ≤ ENNReal.ofReal ε) :
    |d - r| ≤ m * ε + η := by
  have h := G.hybrids.bias_le hide
  have he : (m : ℝ≥0∞) * ENNReal.ofReal ε = ENNReal.ofReal ((m : ℝ) * ε) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [he] at h
  have hc := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hε)).mp h
  rw [G.reference]
  calc
    _ = |(d - (G.zeroBranch + G.simulatedCycle)) + (G.simulatedCycle - G.honestCycle)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [G.sampling, hc])

/-- The same initialized dilation is tested for balance on all inputs and
    then run on the particular purified input. The continuation includes
    the answer, the public transcript, and any later verifier interactions. -/
structure Round (P : BitProtocol) (n m : ℕ) (real simulated η : ℝ) where
  aux : ℕ
  work : ℕ
  J : OpeningSpace aux →ₗᵢ[ℂ] OpeningSpace work
  test : OpeningSpace work →L[ℂ] OpeningSpace work
  projective : IsStarProjection test
  x : OpeningSpace aux
  unit : ‖x‖ = 1
  F : OpeningSpace work →L[ℂ] OpeningSpace work
  contraction : ‖F‖ ≤ 1
  balance : ∀ y : OpeningSpace aux, ‖y‖ = 1 →
    Nonempty (Guess P n m (2 * ‖test (J y)‖^2) 1 η)
  response : Guess P n m (2 * (⟪test (J x), F (test (J x))⟫_ℂ).re) real η
  output : simulated = (⟪oneRewind J test x, F (oneRewind J test x)⟫_ℂ).re

theorem Round.bound {P n m a b η} (S : Round P n m a b η) {ε : ℝ}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hide : ∀ R, (views P n R).traceDistance ≤ ENNReal.ofReal ε) :
    |b-a| ≤ 7 * (m * ε + η) := by
  let δ := (m : ℝ) * ε + η
  have hd : 0 ≤ δ := add_nonneg (mul_nonneg (Nat.cast_nonneg m) hε) hη
  have hbal := compressedEffect_error_le S.J S.projective hd (fun y hy => by
    obtain ⟨g⟩ := S.balance y hy
    have hg := g.bound hε hide
    apply abs_le.mpr
    obtain ⟨hl,hu⟩ := abs_le.mp hg
    constructor <;> linarith only [hl,hu,hd])
  have hq := abs_oneRewind_test_sub_matched_le S.J S.projective hbal S.F S.contraction S.unit
  have hr := S.response.bound hε hide
  rw [S.output]
  set z := (⟪oneRewind S.J S.test S.x, S.F (oneRewind S.J S.test S.x)⟫_ℂ).re
  set t := 2 * (⟪S.test (S.J S.x), S.F (S.test (S.J S.x))⟫_ℂ).re
  have h := abs_sub_le z t a
  change |z - t| ≤ 6 * δ at hq
  change |t - a| ≤ δ at hr
  change |z-a| ≤ 7 * δ
  linarith only [h,hq,hr]

/-- Replacing one round at a time, with the tested effect pulled back
    through all remaining rounds on the verifier and reference. -/
structure Rounds (P : BitProtocol) (n m k : ℕ) (v : ReceiverViews) (η : ℝ) where
  history : ∀ T : Operator v.dim, T.PosSemidef → (1-T).PosSemidef →
    ∃ score : ℕ → ℝ, v.effectGap T = score 0 - score k ∧
      ∀ i < k, Nonempty (Round P n m (score i) (score (i+1)) η)

theorem Rounds.distance_le {P n m k v η} (S : Rounds P n m k v η) {ε : ℝ}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hide : ∀ R, (views P n R).traceDistance ≤ ENNReal.ofReal ε) :
    v.traceDistance ≤ ENNReal.ofReal (k * (7 * (m * ε + η))) := by
  apply v.traceDistance_le_of_all_effects
  intro T hT hTc
  obtain ⟨s,hgap,hs⟩ := S.history T hT hTc
  rw [hgap, abs_sub_comm]
  apply ENNReal.ofReal_le_ofReal
  suffices ∀ j ≤ k, |s j-s 0| ≤ (j : ℝ) * (7 * (m * ε + η)) from this k le_rfl
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    obtain ⟨step⟩ := hs j hj
    have h := abs_sub_le (s (j+1)) (s j) (s 0)
    have hp := ih (Nat.le_of_succ_le hj)
    have hn := step.bound hε hη hide
    push_cast
    linarith only [h,hp,hn]

end
end OwfCommit.SimulationBounds
