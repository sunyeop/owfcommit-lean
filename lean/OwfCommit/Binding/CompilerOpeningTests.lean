import OwfCommit.Binding.CompilerOpeningHybrid
import OwfCommit.Binding.NativeHybrid

/-! Connect the verified sender's opening measurements to the existing
stopped-copy compiler interface. -/
namespace OwfCommit.CompilerTarget

open scoped Classical
noncomputable section

namespace OpeningHybrid

/-- The initial test runs the original adversary and the actual share
measurement. Subsequent tests may run the specified recorder changes. -/
def tests {G : ℕ} [NeZero G] (t : OpeningTest) (P : BitProtocol) (n : ℕ)
    (shares : List (Fin t.dim → Bool)) (negate : Bool) (after : ℕ → Bool → PMF Bool) :
    ℕ → Bool → PMF Bool
  | 0 => initial (G := G) t P n shares negate
  | i+1 => after i

end OpeningHybrid

/-- Install the verified opening experiment at the start of the compiler.
Separate probability bounds for the two challenges suffice for each repair
step. The terminal matching condition compares the final implemented
test to the reflected histories. -/
def HybridTests.ofOpening
    {H : TargetHashGame} {n G C W : ℕ} [Fintype (H.Key n)] [NeZero G]
    {program : Program (H.hash n) C W} {loss tail : ℝ}
    (t : OpeningTest) (P : BitProtocol) (shares : List (Fin t.dim → Bool)) (fit : shares.length ≤ G)
    (negate : Bool) (terminal : TerminalLaw program) (after : ℕ → Bool → PMF Bool) (reject : ℝ)
    (final : ∀ b, probability (OpeningHybrid.tests (G := G) t P n shares negate after C b) =
      reject + terminal.mode b)
    (cost : Fin C → ℝ)
    (step : ∀ (i : Fin C) b,
      |probability (OpeningHybrid.tests (G := G) t P n shares negate after i.val b) -
        probability (OpeningHybrid.tests (G := G) t P n shares negate after (i.val+1) b)| ≤ cost i)
    (total : (∑ i, cost i) ≤ loss) (tailBudget : (1/2 : ℝ)^terminal.realCopies / 2 ≤ tail) :
    HybridTests (G := G) program (orient negate (t.shareGapSum P n shares)) loss tail where
  terminal := terminal
  shareTest := OpeningHybrid.paddedShare t P n shares negate
  test := OpeningHybrid.tests t P n shares negate after
  shares := (OpeningHybrid.padded_sum t P n shares negate fit).symm
  initial _ := rfl
  reject := reject
  finalTest := final
  repairBudget := by
    let score (i : ℕ) (b : Bool) := probability (OpeningHybrid.tests (G := G) t P n shares negate after i b)
    change (∑ i : Fin C, ((score i false - score i true) -
      (score (i.val+1) false - score (i.val+1) true)) / 2) ≤ loss
    have row (i : Fin C) : ((score i false - score i true) -
        (score (i.val+1) false - score (i.val+1) true)) / 2 ≤ cost i := by
      have hfalse := (le_abs_self (score i false - score (i.val+1) false)).trans (step i false)
      have htrue := (neg_le_abs (score i true - score (i.val+1) true)).trans (step i true)
      linarith
    exact (Finset.sum_le_sum fun i _ => row i).trans total
  tailBudget := tailBudget

/-- Translate the compiler numerator to the signed gap of the attacker
against the public-abort protocol. -/
theorem OpeningHybrid.stopped_numerator
    (R : PublicStop.Rule) (P : BitProtocol) (U : HonestOpeningRealization P)
    (n : ℕ) (t : OpeningTest) (negate : Bool) :
    let r := R.restrictedTest n t
    orient negate (r.shareGapSum P n (U.shareLabels r n)) =
      orient negate (t.signedGap (R.protocol P) n) := by
  dsimp only
  rw [← U.signedGap_eq_decodedShareGapSum, R.restricted_gap]

end
end OwfCommit.CompilerTarget
