import OwfCommit.Model.CommitmentGames

/-!
# Measuring the bit of a verified opening

The signed gap in Definition 3.3 depends on coherence between valid openings
of opposite bits. Measuring the bit preserves coherence between witnesses for
the same bit. These identities hold for subnormalized states, so the trace
still includes the probability of passing verification.
-/

namespace OwfCommit.OpeningTest

/-- The cross-bit part of the verified opening matrix in Equation (3.1). -/
def validCrossBitTerms (test : OpeningTest) (P : BitProtocol) (n : ℕ) : Operator test.dim :=
  fun i j =>
    if P.verify n (test.transcript i) (test.bit i) (test.witness i) = true ∧
       P.verify n (test.transcript j) (test.bit j) (test.witness j) = true ∧
       test.bit i ≠ test.bit j then test.state i j else 0

theorem challengeState_sub_eq_validCrossBitTerms (test : OpeningTest) (P : BitProtocol) (n : ℕ) :
    test.challengeState P n false - test.challengeState P n true = test.validCrossBitTerms P n := by
  ext i j
  by_cases hbit : test.bit i = test.bit j <;>
    cases hi : P.verify n (test.transcript i) (test.bit i) (test.witness i) <;>
    cases hj : P.verify n (test.transcript j) (test.bit j) (test.witness j) <;>
    simp [challengeState, validCrossBitTerms, Matrix.sub_apply, hi, hj, hbit]

theorem signedGap_eq_trace_validCrossBitTerms (test : OpeningTest) (P : BitProtocol) (n : ℕ) :
    test.signedGap P n = (test.effect * test.validCrossBitTerms P n).trace.re := by
  rw [signedGap, ← test.challengeState_sub_eq_validCrossBitTerms, mul_sub,
    Matrix.trace_sub, Complex.sub_re]

/-- The effect may be arbitrary when the accepted state is block diagonal in the bit. -/
theorem signedGap_eq_zero_of_valid_bit_diagonal (test : OpeningTest) (P : BitProtocol) (n : ℕ)
    (h : ∀ i j, P.verify n (test.transcript i) (test.bit i) (test.witness i) = true →
      P.verify n (test.transcript j) (test.bit j) (test.witness j) = true →
      test.bit i ≠ test.bit j → test.state i j = 0) : test.signedGap P n = 0 := by
  have hzero : test.validCrossBitTerms P n = 0 := by
    ext i j
    unfold validCrossBitTerms
    split_ifs with hvalid
    · exact h i j hvalid.1 hvalid.2.1 hvalid.2.2
    · rfl
  simp [test.signedGap_eq_trace_validCrossBitTerms, hzero]

/-- A nonzero gap requires a common transcript with coherent valid openings of both bits. -/
theorem exists_valid_opposite_openings_of_signedGap_ne_zero (test : OpeningTest)
    (P : BitProtocol) (n : ℕ) (hgap : test.signedGap P n ≠ 0) :
    ∃ i j, test.transcript i = test.transcript j ∧
      P.verify n (test.transcript i) (test.bit i) (test.witness i) = true ∧
      P.verify n (test.transcript j) (test.bit j) (test.witness j) = true ∧
      test.bit i ≠ test.bit j ∧ test.state i j ≠ 0 := by
  by_contra hnone
  apply hgap
  apply test.signedGap_eq_zero_of_valid_bit_diagonal
  intro i j hi hj hij
  by_contra hstate
  exact hnone ⟨i, j, not_ne_iff.mp (fun ht => hstate (test.classical_state i j ht)),
    hi, hj, hij, hstate⟩

end OwfCommit.OpeningTest
