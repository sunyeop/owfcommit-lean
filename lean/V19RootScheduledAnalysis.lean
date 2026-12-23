import V19RootPrefixCalibrationNative
import V19RootNativeCycle
import V19RootTerminalMask

/-! Assemble the scheduled root certificate from the native active
cycle and the terminal estimate at the original reached mask. -/
namespace OwfCommit.V19RootScheduledAnalysis

open ClassicalInteraction NativeSenderOpening ProverInstruments
open V19PublicKey V19RootPrefixCalibrationNative V19RootScheduledSetup
open V19HeavyWorkspaceSender V19RetainedWorkspace
open scoped Classical
noncomputable section
set_option quotPrecheck false

attribute [local irreducible] V19Grid.schedule V19CommonPhysicalRoot.masks
  V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
set_option allowUnsafeReducibility true in
attribute [local reducible] V19RootScheduledSetup.Parameters.setup V19FreshRootSetup.Setup.sender
  V19FiniteGateCompiler.Sender.install V19OperationalSourceEstimate.Input.native
  V19HeavyOperationalRecorder.recorder V19HeavySharedRecorder.circuit retainedCircuit circuit

open private OwfCommit.V19FreshRootPrefix.Mask from V19FreshRootPrefix
open private OwfCommit.V19PublicModel.J OwfCommit.V19PublicModel.s OwfCommit.V19PublicModel.copy from V19PublicModel
open private OwfCommit.V19RootCoverage.cut from V19RootCoverage

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ}
  (G : Parameters I f n h sign k) (b : ℕ)

local notation "U" => (G.setup b)
local notation "Q" => ((U).input b).native.recorder
local notation "cutoff" => (V19PublicRepairSchedule.nativeCutoff (Q) k)
local notation "raw" => (G.raw b)
local notation "fuel" => (G.precision b)
local notation "tol" => (V19PublicRepairSchedule.η fuel/2)

private abbrev chosen (c : Fin (OwfCommit.V19PublicModel.J I f n))
    (j : Fin (OwfCommit.V19PublicModel.s I f n)) :=
  OwfCommit.V19PublicModel.copy (n := n) I f c j

set_option maxHeartbeats 500000 in
private abbrev control (m : OwfCommit.V19FreshRootPrefix.Mask U b) : G.circuit.Control := m.control

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2000 in
private theorem cycle_at (analysis : V19FiniteGateCompiler.Estimates)
    (c : Fin (OwfCommit.V19PublicModel.J I f n)) (j : Fin (OwfCommit.V19PublicModel.s I f n))
    (m : OwfCommit.V19FreshRootPrefix.Mask U b)
    (seen : (m.transcript,m.packet,control G b m) ∈
      V19CommonPhysicalRoot.masks G.circuit (V19Grid.schedule I.wire f) n
        (V19Abort.rule I.wire f) (OwfCommit.V19RootCoverage.cut I f n (chosen c j)))
    (ω : (U).Outcome) (σ : State (G.circuit.memory * InstrumentDilation.workspace (trialAt U b c j m))) :
    beforeAt U b c j m σ.density - groupedAt U b c j m raw tol fuel ω σ.density ≤
      V19PublicRepairSchedule.cycle ((candidatesAt U b c j m).card+2) cutoff := by
  cases ω
  let S := candidatesAt U b c j m
  have active := V19RootNativeCycle.active_cycle G c j m.transcript m.packet (control G b m) b S seen analysis σ
  exact (congrArg₂ (· - ·) (nativeGuess_score U b c j m σ.density).symm
    (groupedAt_scores U b c j m raw tol fuel () σ.density)).le.trans
      (active.trans_eq (congrArg (V19PublicRepairSchedule.cycle (S.card+2)) (G.cutoff b).symm))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2000 in
/-- The scheduled native root rates hold on all positive original prefix
blocks. The local active bound is applied to their reduced states. -/
def rootAnalysis (analysis : V19FiniteGateCompiler.Estimates) : V19FreshRootPrefix.RootAnalysis U b where
  prefixes c j m seen :=
    { cycleRate := fun _ _ => V19PublicRepairSchedule.cycle ((candidatesAt U b c j m).card+2) cutoff
      finalRate := fun _ _ => V19PublicRepairSchedule.terminal cutoff
      cycleRate_nonneg := fun _ _ => cycle_nonneg _ _
      cmsz := cyclePrefix U b c j m raw tol fuel rfl
        (cycle_at G b analysis c j m (V19RootTerminalMask.selected_mask G b c j m seen))
      estimate := V19RootTerminalMask.prefix_estimate G b c j m analysis.repeated seen }
  cycleRate _ _ _ _ _ := le_rfl
  terminalRate _ _ _ _ _ := le_rfl

end
end OwfCommit.V19RootScheduledAnalysis
