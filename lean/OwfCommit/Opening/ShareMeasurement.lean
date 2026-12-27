import OwfCommit.Opening.OpeningMeasurement
import OwfCommit.Commitment.XorHybrid

/-!
# The XOR share identity for the verified opening game

The verifier enforces parity only on accepted openings. Both challenges
project onto that subspace before any bit measurement.
-/

namespace OwfCommit.OpeningTest

/-- Numerator of the signed gap for a uniformly sampled share, with zero
    contribution from any padding indices. The state retains its acceptance weight. -/
noncomputable def shareGapSum (test : OpeningTest) (P : BitProtocol) (n : ℕ)
    (shares : List (Fin test.dim → Bool)) : ℝ :=
  ((XorHybrid.shareDifferences shares (test.challengeState P n false)).map
    fun Δ => (test.effect * Δ).trace.re).sum

/-- On the postselected state, measuring the verified message bit measures parity. -/
theorem challengeState_true_eq_parity_dephase (test : OpeningTest) (P : BitProtocol) (n : ℕ)
    (shares : List (Fin test.dim → Bool))
    (h : ∀ i, P.verify n (test.transcript i) (test.bit i) (test.witness i) = true →
      test.bit i = XorHybrid.parityLabel shares i) :
    test.challengeState P n true =
      XorHybrid.dephase (XorHybrid.parityLabel shares) (test.challengeState P n false) := by
  ext i j : 1
  cases hi : P.verify n (test.transcript i) (test.bit i) (test.witness i) <;>
    cases hj : P.verify n (test.transcript j) (test.bit j) (test.witness j) <;>
    simp [challengeState, XorHybrid.dephase, hi, hj]
  rw [h i hi, h j hj]

/-- The global opening game's signed gap equals the sum of its single-share hybrid gaps. -/
theorem signedGap_eq_shareGapSum (test : OpeningTest) (P : BitProtocol) (n : ℕ)
    (shares : List (Fin test.dim → Bool))
    (h : ∀ i, P.verify n (test.transcript i) (test.bit i) (test.witness i) = true →
      test.bit i = XorHybrid.parityLabel shares i) :
    test.signedGap P n = test.shareGapSum P n shares := by
  rw [test.signedGap_eq_trace_validCrossBitTerms,
    ← test.challengeState_sub_eq_validCrossBitTerms,
    test.challengeState_true_eq_parity_dephase P n shares h]
  exact XorHybrid.signed_gap_telescope shares (test.challengeState P n false) test.effect

end OwfCommit.OpeningTest
