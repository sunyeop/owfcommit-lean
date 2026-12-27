import OwfCommit.Binding.CompilerCoin
import OwfCommit.Binding.CompilerStopping

/-!
# Combining the recording and target collision bounds

The hybrid tracks how recording changes the guessing probability one copy at a time. Coupling
the trials to the root recorder bounds the probability of a miss. The fair branch coins limit
the probability of finishing without a stop.
-/
namespace OwfCommit.CompilerTarget
open RecorderArgument
open scoped Classical ENNReal
noncomputable section

/-- The original and recorded tests with their retained public history
registers. The data include the signed hybrid identities for this test.
The target collision, missing event and fair-coin bounds are derived. -/
structure Hybrid {H : TargetHashGame} {n G C W : ℕ} [Fintype (H.Key n)]
    (P : Program (H.hash n) C W) (gap loss tail : ℝ) where
  share : Fin G → ℝ
  xorSum : gap = ∑ u, share u
  guess : ℕ → ℝ
  initial : guess 0 = (∑ u, (1 + share u) / 2) / (G : ℝ)
  repair : Fin C → ℝ
  step : ∀ i : Fin C, guess i - guess (i.val+1) ≤ repair i
  budget : ∑ i, repair i ≤ loss
  accepted : ∑ u : Fin C × Fin (Fintype.card P.Path),
    (P.block (H.keygen n) u.1 (P.index u.2)).alpha ≤ 1
  coins : CoinProcess
  realCopies : ℕ
  padded : realCopies ≤ C
  leftover : Fin coins.count → ReflectedHistory
  normalized : ∀ x, (leftover x).alpha ≤ 1
  finalGuess : guess C = 1/2 + ((∑ x, coins.reached realCopies x * (leftover x).gap) +
    ∑ u : Fin C × Fin (Fintype.card P.Path), (P.block (H.keygen n) u.1 (P.index u.2)).gap) / 2
  tailBudget : (1/2 : ℝ)^realCopies / 2 ≤ tail

def hybridBounds {H : TargetHashGame} {n G C W : ℕ} [Fintype (H.Key n)]
    [NeZero G] [NeZero C] [NeZero W] {A : H.Attack} {gap loss tail : ℝ}
    {P : Program (H.hash n) C W} (S : Stages H A n C W P) (D : Hybrid (G := G) P gap loss tail)
    {miss : ℝ} (rootBound : (∑ i, ∑ j, (P.block (H.keygen n) i (P.index j)).branchMass
      (P.phase i (P.index j)) false) ≤ miss) :
    CompilerBoundsAt G C W gap ((H.experiment A n) true).toReal miss loss tail where
  grid_pos := NeZero.pos G
  copies_pos := NeZero.pos C
  shareGap := D.share
  xorGap := D.xorSum
  guess := D.guess
  initialGuess := D.initial
  copyLoss := D.repair
  localLoss := D.step
  totalLoss := D.budget
  historySlots := Fintype.card P.Path
  history u := P.block (H.keygen n) u.1 (P.index u.2)
  tookFirst u := P.phase u.1 (P.index u.2)
  acceptedMass := D.accepted
  unmatchedSlots := D.coins.count
  unmatched x := scaled (D.leftover x) (D.coins.reached D.realCopies x)
  finalGuess := by simpa only [scaled_gap _ (D.coins.reached_nonneg _ _)] using D.finalGuess
  realCopies := D.realCopies
  realCopies_le := D.padded
  remaining := D.coins.mass
  start := D.coins.start
  fairCoin i _ := D.coins.fair i
  unmatchedMass := by
    apply Finset.sum_le_sum
    intro x _
    rw [scaled_alpha _ (D.coins.reached_nonneg _ _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (D.normalized x) (D.coins.reached_nonneg _ _)
  tailBudget := D.tailBudget
  collision := P.collision (H.keygen n)
  missing i := ∑ j, (P.block (H.keygen n) i (P.index j)).branchMass (P.phase i (P.index j)) false
  branchOne := P.block_first (H.keygen n)
  branchTwo _ := le_rfl
  uniformCollision := by rw [S.game, P.game_true]
  totalMiss := rootBound

def hybridCompiler {H : TargetHashGame} {n G C W : ℕ} [Fintype (H.Key n)]
    [NeZero G] [NeZero C] [NeZero W] {A : H.Attack} {gap loss tail : ℝ}
    {P : Program (H.hash n) C W} (S : Stages H A n C W P) (D : Hybrid (G := G) P gap loss tail)
    {M : Machines} {E : Execution M} (J : Program.TrialCoupling P (H.keygen n) E) :
    CompilerBoundsAt G C W gap ((H.experiment A n) true).toReal ((C : ℝ)*E.missing W) loss tail :=
  hybridBounds S D J.bound

end
end OwfCommit.CompilerTarget
