import OwfCommit.Commitment.PublicStop
import OwfCommit.Opening.OpeningRepresentation

/-!
# Collapse binding under a public stopping rule

Projecting onto transcripts that pass the public check preserves the signed opening gap of
the stopped protocol. A lift of these restricted tests to attacks on the original protocol
transfers collapse binding.
-/
namespace OwfCommit.PublicStop.Rule
open Matrix
open scoped ComplexOrder
variable (R : PublicStop.Rule)
noncomputable section

private def keep (n : ℕ) (t : OpeningTest) : Operator t.dim :=
  Matrix.diagonal fun i => if R.valid n (t.transcript i) then 1 else 0

private theorem kept_entry (n : ℕ) (t : OpeningTest) (i j : Fin t.dim) :
    (R.keep n t * t.state * (R.keep n t).conjTranspose) i j =
      if R.valid n (t.transcript i) && R.valid n (t.transcript j) then t.state i j else 0 := by
  cases hi : R.valid n (t.transcript i) <;> cases hj : R.valid n (t.transcript j) <;>
    simp [keep,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,hi,hj]

/-- Drop the public transcripts that failed the grammar. This leaves the
private register and coherence of every surviving transcript unchanged. -/
def restrictedTest (n : ℕ) (t : OpeningTest) : OpeningTest where
  __ := t
  state := R.keep n t * t.state * (R.keep n t).conjTranspose
  state_pos := t.state_pos.mul_mul_conjTranspose_same _
  trace_le_one := by
    apply le_trans _ t.trace_le_one
    simp only [Matrix.trace,Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    change ((R.keep n t * t.state * (R.keep n t).conjTranspose) i i).re ≤ (t.state i i).re
    rw [R.kept_entry n t i i]
    cases R.valid n (t.transcript i) <;> simp [(Complex.nonneg_iff.mp (t.state_pos.diag_nonneg (i := i))).1]
  classical_state := by
    intro i j different
    rw [kept_entry,t.classical_state i j different]
    simp

theorem challenge_restricted (P : BitProtocol) (n : ℕ) (t : OpeningTest) (b : Bool) :
    (R.restrictedTest n t).challengeState P n b = t.challengeState (R.protocol P) n b := by
  ext i j : 1
  change Fin t.dim at i j
  simp only [OpeningTest.challengeState,restrictedTest,protocol]
  rw [R.kept_entry n t i j]
  have mask (a b c u v : Bool) (z : ℂ) :
      (if a && b && c then (if u && v then z else 0) else 0) =
        (if u && a && (v && b) && c then z else 0) := by
    cases u <;> cases v <;> simp
  exact mask _ _ _ _ _ _

theorem restricted_gap (P : BitProtocol) (n : ℕ) (t : OpeningTest) :
    (R.restrictedTest n t).signedGap P n = t.signedGap (R.protocol P) n := by
  unfold OpeningTest.signedGap
  rw [challenge_restricted,challenge_restricted]
  rfl

structure Lift (B : SenderSemantics) (P : BitProtocol) where
  attack : B.Attack → B.Attack
  represents : ∀ a n, Nonempty (OpeningRepresentation.Map
    (R.restrictedTest n (B.openingTest (R.protocol P) a n)) (B.openingTest P (attack a) n))

theorem collapseBinding (P : BitProtocol) (B : SenderSemantics) (L : R.Lift B P)
    (binding : CollapseBinding B.execution P) : CollapseBinding B.execution (R.protocol P) := by
  intro a
  convert binding (L.attack a) using 1
  funext n
  have ⟨J⟩ := L.represents a n
  have eqScore (b : Bool) := J.score P n b
  change _ = ENNReal.ofReal |(B.openingTest P (L.attack a) n).signedGap P n|
  congr 2
  unfold OpeningTest.signedGap
  simp only [OpeningMixture.score,challenge_restricted] at eqScore
  rw [eqScore false,eqScore true]
  rfl

end
end OwfCommit.PublicStop.Rule
