import OwfCommit.Extraction.SuccessBound.Scale
import OwfCommit.Extraction.SuccessBound.Identity

/-! The native CHV games and the finite branch estimates. The remaining
operational estimates concern restricted branch norms at positive depth. -/
namespace OwfCommit.ExtractionBoundGames

open CHVDiscreteCut ExtractionBoundTail ExtractionBoundScale ExtractionBoundIdentity
open CHVCommonGame CHVSetupBound PublicHashKey OperationalPooledCHV
open CHVPhysicalTarget
open scoped Classical
noncomputable section
attribute [local irreducible] ProtocolGrid.schedule
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))
  (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))

local notation "q₀" => TreeSourceExtraction.labelWidth n (D n)

/-- Success probability conditioned on the outer uniform strategy index,
including both context and original target averaging. -/
def branchScore (s : Fin (cut.val+1)) : ℝ :=
  ∑ i, (context i).toReal * ∑ y : Bits q₀, ((PMF.uniformOfFintype (Bits q₀)) y).toReal *
    witnessScore X c j context params.coin params.positive_real params.half_real cut s i y

theorem branchScore_nonneg (s : Fin (cut.val+1)) :
    0 ≤ branchScore X c j context cut s := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg ?_
  refine Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg ?_
  rw [witnessScore_eq_test]
  exact ENNReal.toReal_nonneg

theorem mean_eq :
    meanScore (branchScore X c j context cut) =
      extractionProbability X c j cut context params.coin params.positive_real params.half_real :=
  (extractionProbability_eq X c j cut context params.coin params.positive_real params.half_real).symm

/-- The only use of the residual branch analysis here is for a positive
prefix. The cut, noise, actual finite experiment and strategy scores are
fixed in advance. -/
def BranchTriangle : Prop :=
  ∀ {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k b : ℕ}
    (X : Native I f n h sign k b) (a : ℕ) c j,
    let m := TreeSourceExtraction.pivots n (D n)
    let q := TreeSourceExtraction.labelWidth n (D n)
    let cut := depth m n a params.cutoff
    let ctx := PMF.pure (0 : Fin 1)
    0 < cut.val →
    Triangle q (tail m n a params.cutoff) (honestProbability X c j cut ctx)
      (branchScore X c j ctx cut)

/-- All lengths and all precisions, with a single rational coin, integer
cutoff, and positive real constant. -/
theorem native_lower_bound (hbranch : BranchTriangle (I := I) (f := f)) :
    CHVIdealBound.LowerBound (I := I) (f := f) params factor := by
  intro n h sign k b X a c j ε q cut hk _ hp
  let ctx := PMF.pure (0 : Fin 1)
  rcases Nat.eq_zero_or_pos cut.val with hz | hz
  · exact zero_depth X c j ctx params factor a hk.1
      (by norm_num [factor,params]) hz hp.le
  · rw [← mean_eq X c j ctx cut]
    exact positive_scale (ThresholdParameters.output n 0) (TreeSourceExtraction.pivots n (D n)) n a
      hk.1 hz hp.le (branchScore_nonneg X c j ctx cut) (hbranch X a c j hz)

theorem ideal (hbranch : BranchTriangle (I := I) (f := f)) :
    ∃ (cfg : Parameters) (δ : ℝ), 0 < δ ∧ CHVIdealBound.LowerBound (I := I) (f := f) cfg δ :=
  ⟨params,factor,by norm_num [factor],native_lower_bound hbranch⟩

end
end OwfCommit.ExtractionBoundGames
