import OwfCommit.Binding.NativeCompiler

/-!
# Signed opening gaps at a random stopping time

The gap between coherent and measured acceptance splits into contributions from stopped
copies and surviving histories. At each copy the accepted mass is at most half the mass
reaching that copy.
-/
namespace OwfCommit.CompilerTarget
open SourceRepairCost
open scoped Classical ENNReal
noncomputable section

namespace ReflectedScore
/-- Acceptance with coherent openings or after measuring the bit. -/
def acceptance (h : ReflectedHistory) : Bool → ℝ
  | false => ‖h.accept.starProjection (h.state false + h.state true)‖^2
  | true => ‖h.accept.starProjection (h.state false)‖^2 + ‖h.accept.starProjection (h.state true)‖^2

theorem difference (h : ReflectedHistory) : acceptance h false - acceptance h true = h.gap := rfl
end ReflectedScore

structure TerminalLaw {H : TargetHashGame} {n C W : ℕ} [Fintype (H.Key n)]
    (P : Program (H.hash n) C W) where
  coins : CoinProcess
  realCopies : ℕ
  padded : realCopies ≤ C
  /-- Continuation after the one stopping coin value from each pre-coin
  state. Aborts have no reflected history. -/
  stopped : Fin C → Fin coins.count → PMF (Option P.Path)
  marginal : ∀ i z, P.hit i z → 0 < (P.row i z.1 z.2.1 z.2.2).history.alpha →
    P.weight (H.keygen n) i z =
      ∑ x, (coins.reached i x / 2) * ((stopped i x) (some z)).toReal
  leftover : Fin coins.count → ReflectedHistory
  normalized : ∀ x, (leftover x).alpha ≤ 1

namespace TerminalLaw
variable {H : TargetHashGame} {n C W : ℕ} [Fintype (H.Key n)]
    {P : Program (H.hash n) C W} (D : TerminalLaw P)

theorem copy_mass (i : Fin C) :
    (∑ z : P.Path, (P.block (H.keygen n) i z).alpha) ≤ D.coins.mass i / 2 := by
  let f (x : Fin D.coins.count) (z : P.Path) := D.coins.reached i x / 2 * ((D.stopped i x) (some z)).toReal
  have row (z : P.Path) : (P.block (H.keygen n) i z).alpha ≤ ∑ x, f x z := by
    have nn : 0 ≤ ∑ x, f x z :=
      Finset.sum_nonneg fun x _ => mul_nonneg (by linarith [D.coins.reached_nonneg i x]) ENNReal.toReal_nonneg
    by_cases hit : P.hit i z
    · simp only [Program.block,hit,ite_true,scaled_alpha _ (P.weight_nonneg ..)]
      by_cases pos : 0 < (P.row i z.1 z.2.1 z.2.2).history.alpha
      · rw [← D.marginal i z hit pos]
        simpa using mul_le_mul_of_nonneg_left (P.row i z.1 z.2.1 z.2.2).normalized (P.weight_nonneg (H.keygen n) i z)
      · have zero := le_antisymm (le_of_not_gt pos) (P.row i z.1 z.2.1 z.2.2).history.alpha_nonneg
        simpa only [zero,mul_zero] using nn
    · simpa only [Program.block,hit,ite_false,scaled_alpha _ le_rfl,zero_mul] using nn
  refine (Finset.sum_le_sum fun z _ => row z).trans ?_
  rw [Finset.sum_comm]
  unfold CoinProcess.mass
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro x _
  change (∑ z : P.Path, D.coins.reached i x / 2 * ((D.stopped i x) (some z)).toReal) ≤ _
  rw [← Finset.mul_sum]
  have one := expectation_const (D.stopped i x) 1
  simp only [expectation,Fintype.sum_option,mul_one] at one
  have small : ∑ z : P.Path, ((D.stopped i x) (some z)).toReal ≤ 1 := by
    linarith [ENNReal.toReal_nonneg (a := D.stopped i x none)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left small (div_nonneg (D.coins.reached_nonneg i x) (by norm_num))

include D in
theorem accepted :
    (∑ u : Fin C × Fin (Fintype.card P.Path), (P.block (H.keygen n) u.1 (P.index u.2)).alpha) ≤ 1 := by
  have prefixBound (t : ℕ) : (∑ i : Fin t, D.coins.mass i / 2) + D.coins.mass t ≤ 1 := by
    induction t with
    | zero => simpa using D.coins.start
    | succ t ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin t, D.coins.mass i / 2) + D.coins.mass t/2 + D.coins.mass (t+1) ≤ 1
      linarith [D.coins.fair t]
  have hn : 0 ≤ D.coins.mass C := Finset.sum_nonneg fun x _ => D.coins.reached_nonneg C x
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (g := fun i : Fin C => D.coins.mass i / 2) fun i _ => ?_).trans (by linarith [prefixBound C])
  rw [P.index.sum_comp (fun z => (P.block (H.keygen n) i z).alpha)]
  exact D.copy_mass i

def mode (measured : Bool) : ℝ :=
  (∑ x, D.coins.reached D.realCopies x * ReflectedScore.acceptance (D.leftover x) measured) +
    ∑ u : Fin C × Fin (Fintype.card P.Path),
      ReflectedScore.acceptance (P.block (H.keygen n) u.1 (P.index u.2)) measured

theorem diff : D.mode false - D.mode true =
    (∑ x, D.coins.reached D.realCopies x * (D.leftover x).gap) +
    ∑ u : Fin C × Fin (Fintype.card P.Path), (P.block (H.keygen n) u.1 (P.index u.2)).gap := by
  unfold mode
  rw [add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp only [← mul_sub,ReflectedScore.difference]
end TerminalLaw

def probability (q : PMF Bool) := (q true).toReal

/-- Two probability laws at each hybrid. Rejection contributes the same
score in both final tests. The sign convention is coherent minus measured. -/
structure HybridTests {H : TargetHashGame} {n G C W : ℕ} [Fintype (H.Key n)] [NeZero G]
    (P : Program (H.hash n) C W) (gap loss tail : ℝ) where
  terminal : TerminalLaw P
  shareTest : Fin G → Bool → PMF Bool
  test : ℕ → Bool → PMF Bool
  shares : gap = ∑ j, (probability (shareTest j false) - probability (shareTest j true))
  initial : ∀ b, test 0 b = (PMF.uniformOfFintype (Fin G)).bind fun j => shareTest j b
  reject : ℝ
  finalTest : ∀ b, probability (test C b) = reject + terminal.mode b
  /-- Comparison of the two implemented tests with the measured source
  and root recorder's loss budget. -/
  repairBudget : (∑ i : Fin C,
    ((probability (test i false) - probability (test i true)) -
     (probability (test (i.val+1) false) - probability (test (i.val+1) true)))/2) ≤ loss
  tailBudget : (1/2 : ℝ)^terminal.realCopies / 2 ≤ tail

namespace HybridTests
variable {H : TargetHashGame} {n G C W : ℕ} [Fintype (H.Key n)] [NeZero G]
  {P : Program (H.hash n) C W} {gap loss tail : ℝ} (D : HybridTests (G := G) P gap loss tail)

def guess (i : ℕ) := (1 + (probability (D.test i false) - probability (D.test i true))) / 2

private theorem startMode (b : Bool) : probability (D.test 0 b) = (∑ j, probability (D.shareTest j b)) / (G : ℝ) := by
  rw [D.initial,probability,PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [PMF.uniformOfFintype_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
      Fintype.card_fin,← Finset.mul_sum,div_eq_inv_mul,probability]
  · intro i _
    exact ENNReal.mul_ne_top ((PMF.uniformOfFintype (Fin G)).apply_ne_top i) ((D.shareTest i b).apply_ne_top true)

def hybrid : Hybrid (G := G) P gap loss tail where
  share j := probability (D.shareTest j false) - probability (D.shareTest j true)
  xorSum := D.shares
  guess := D.guess
  initial := by
    rw [guess,D.startMode,D.startMode]
    simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne G)]
  repair i := ((probability (D.test i false) - probability (D.test i true)) -
     (probability (D.test (i.val+1) false) - probability (D.test (i.val+1) true)))/2
  step i := by unfold guess; linarith
  budget := D.repairBudget
  accepted := D.terminal.accepted
  coins := D.terminal.coins
  realCopies := D.terminal.realCopies
  padded := D.terminal.padded
  leftover := D.terminal.leftover
  normalized := D.terminal.normalized
  finalGuess := by
    unfold guess
    rw [D.finalTest,D.finalTest,add_sub_add_left_eq_sub,D.terminal.diff]
    ring
  tailBudget := D.tailBudget
end HybridTests
end
end OwfCommit.CompilerTarget
