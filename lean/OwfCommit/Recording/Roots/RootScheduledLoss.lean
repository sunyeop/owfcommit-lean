import OwfCommit.Recording.Roots.RootScheduledAnalysis

/-! Root recording loss in the original guessing experiment, including
the mass of accepted strings outside the candidate set. The source and
root bounds are applied at the same public cutoff. -/
namespace OwfCommit.RootScheduledLoss

open PublicHashKey PublicRepairSchedule RootScheduledSetup OperationalSourceEstimate
open scoped Classical
noncomputable section
set_option quotPrecheck false

open private OwfCommit.PublicRepairSchedule.physical OwfCommit.PublicRepairSchedule.savedInitial
  OwfCommit.PublicRepairSchedule.root OwfCommit.PublicRepairSchedule.candidates
  OwfCommit.PublicRepairSchedule.iAt OwfCommit.PublicRepairSchedule.root_le
  OwfCommit.PublicRepairSchedule.source_le OwfCommit.PublicRepairSchedule.sourceLoss from OwfCommit.Binding.Reduction.PublicRepairSchedule
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d} {n : ℕ}
  {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ}
  (G : Parameters I f n h sign k) (b : ℕ)

local notation "X" => (FreshRootSetup.Setup.input (Parameters.setup G b) b)
local notation "Q" => (OperationalPooledCHV.Native.recorder (OperationalSourceEstimate.Input.native (X)))
local notation "N" => (PublicRepairSchedule.nativeCutoff (Q) k)

theorem source_tails (H : FiniteGateCompiler.Estimates) : (X).SourceTails := by
  apply UniformEstimateActiveCMSZ.sourceTails (X)
  · unfold UniformEstimateActiveCMSZ.Installed
    rw [G.cutoff b]
    rfl
  · exact (G.setup b).sender.pairs_eq I f h sign k b
  · exact fun D σ => H.repeated D N (UniformEstimateCutoff.native_positive (Q) k) σ
  · exact H.repair N (UniformEstimateCutoff.native_positive (Q) k)

private abbrev Component := Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1)
private abbrev Repetition := Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1)
variable (c : Component (I := I) (f := f) (n := n)) (j : Repetition (I := I) (f := f) (n := n))
local notation "ops" => (OwfCommit.PublicRepairSchedule.physical (Q))
local notation "init" => (OwfCommit.PublicRepairSchedule.savedInitial (Q))
local notation "plan" => (OwfCommit.PublicRepairSchedule.root (Q))
local notation "i" => (OwfCommit.PublicRepairSchedule.iAt I f c j)
local notation "S" => (OwfCommit.PublicRepairSchedule.candidates (Q) c j)

def rootLoss := GuardedTransfer.rootGuessingLoss I f (Q).circuit n h ops init plan some sign (W := (Q).W) c j
def outside := NativeCoverage.outsideMean I f (Q).circuit n h ops init plan c i S (W := (Q).W)

/-- A single terminal estimate is charged, with at most W−1 repairs.
The outside probability is charged once at each virtual iteration. -/
theorem signed_root_loss (H : FiniteGateCompiler.Estimates) :
    rootLoss G b c j ≤ stopCharge (Q).W 27 (G.precision b) + ((Q).W : ℝ)*outside G b c j := by
  let A := RootScheduledAnalysis.rootAnalysis G b H
  let V := (X).native.valid ((G.setup b).word b) A.root
  let budget := (X).calibratedRepair ((G.setup b).word b) A.root (source_tails G b H) A.rates
  have bound := RootRepairBound.component_bound_onSupport I f (Q).circuit n h ops init plan c sign j S (V.repair c j)
  have charges := OwfCommit.PublicRepairSchedule.root_le (Q) V budget c j
  rw [G.cutoff b] at charges
  exact bound.trans (add_le_add charges le_rfl)

/-- From the source entrance through the final root estimate, the outside
mass is the only term that depends on the distribution of the read words. -/
theorem signed_loss (H : FiniteGateCompiler.Estimates) :
    OwfCommit.PublicRepairSchedule.sourceLoss (Q) c j + rootLoss G b c j ≤
      stopCharge (Q).T (sourceBins (Q)) (G.precision b) + stopCharge (Q).W 27 (G.precision b) +
        ((Q).W : ℝ)*outside G b c j := by
  let A := RootScheduledAnalysis.rootAnalysis G b H
  let V := (X).native.valid ((G.setup b).word b) A.root
  let budget := (X).calibratedRepair ((G.setup b).word b) A.root (source_tails G b H) A.rates
  have source := OwfCommit.PublicRepairSchedule.source_le (Q) V budget c j
  rw [G.cutoff b] at source
  simpa only [add_assoc] using add_le_add source (signed_root_loss G b c j H)

end
end OwfCommit.RootScheduledLoss
