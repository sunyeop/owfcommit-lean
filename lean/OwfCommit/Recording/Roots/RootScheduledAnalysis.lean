import OwfCommit.Recording.Roots.RootPrefixCalibrationNative
import OwfCommit.Recording.Roots.RootNativeCycle
import OwfCommit.Recording.Roots.RootTerminalMask

/-! Assemble the scheduled root certificate from the native active
cycle and the terminal estimate at the original reached mask. -/
namespace OwfCommit.RootScheduledAnalysis

open ClassicalInteraction NativeSenderOpening ProverInstruments
open PublicHashKey RootPrefixCalibrationNative RootScheduledSetup
open HeavyWorkspaceSender RetainedWorkspace
open scoped Classical
noncomputable section
set_option quotPrecheck false

attribute [local irreducible] ProtocolGrid.schedule CommonPhysicalRoot.masks
  RootRepairGate.callback RootTerminalEstimate.estimateAt
set_option allowUnsafeReducibility true in
attribute [local reducible] RootScheduledSetup.Parameters.setup FreshRootSetup.Setup.sender
  FiniteGateCompiler.Sender.install OperationalSourceEstimate.Input.native
  HeavyOperationalRecorder.recorder HeavySharedRecorder.circuit retainedCircuit circuit

open private OwfCommit.FreshRootPrefix.Mask from OwfCommit.Recording.Roots.FreshRootPrefix
open private OwfCommit.PublicModel.J OwfCommit.PublicModel.s OwfCommit.PublicModel.copy from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.RootCoverage.cut from OwfCommit.Recording.Roots.RootCoverage

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ}
  (G : Parameters I f n h sign k) (b : ℕ)

local notation "U" => (G.setup b)
local notation "Q" => ((U).input b).native.recorder
local notation "cutoff" => (PublicRepairSchedule.nativeCutoff (Q) k)
local notation "raw" => (G.raw b)
local notation "fuel" => (G.precision b)
local notation "tol" => (PublicRepairSchedule.η fuel/2)

private abbrev chosen (c : Fin (OwfCommit.PublicModel.J I f n))
    (j : Fin (OwfCommit.PublicModel.s I f n)) :=
  OwfCommit.PublicModel.copy (n := n) I f c j

set_option maxHeartbeats 500000 in
private abbrev control (m : OwfCommit.FreshRootPrefix.Mask U b) : G.circuit.Control := m.control

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2000 in
private theorem cycle_at (analysis : FiniteGateCompiler.Estimates)
    (c : Fin (OwfCommit.PublicModel.J I f n)) (j : Fin (OwfCommit.PublicModel.s I f n))
    (m : OwfCommit.FreshRootPrefix.Mask U b)
    (seen : (m.transcript,m.packet,control G b m) ∈
      CommonPhysicalRoot.masks G.circuit (ProtocolGrid.schedule I.wire f) n
        (ExchangeGrammar.rule I.wire f) (OwfCommit.RootCoverage.cut I f n (chosen c j)))
    (ω : (U).Outcome) (σ : State (G.circuit.memory * InstrumentDilation.workspace (trialAt U b c j m))) :
    beforeAt U b c j m σ.density - groupedAt U b c j m raw tol fuel ω σ.density ≤
      PublicRepairSchedule.cycle ((candidatesAt U b c j m).card+2) cutoff := by
  cases ω
  let S := candidatesAt U b c j m
  have active := RootNativeCycle.active_cycle G c j m.transcript m.packet (control G b m) b S seen analysis σ
  exact (congrArg₂ (· - ·) (nativeGuess_score U b c j m σ.density).symm
    (groupedAt_scores U b c j m raw tol fuel () σ.density)).le.trans
      (active.trans_eq (congrArg (PublicRepairSchedule.cycle (S.card+2)) (G.cutoff b).symm))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2000 in
/-- The scheduled native root rates hold on all positive original prefix
blocks. The local active bound is applied to their reduced states. -/
def rootAnalysis (analysis : FiniteGateCompiler.Estimates) : FreshRootPrefix.RootAnalysis U b where
  prefixes c j m seen :=
    { cycleRate := fun _ _ => PublicRepairSchedule.cycle ((candidatesAt U b c j m).card+2) cutoff
      finalRate := fun _ _ => PublicRepairSchedule.terminal cutoff
      cycleRate_nonneg := fun _ _ => cycle_nonneg _ _
      cmsz := cyclePrefix U b c j m raw tol fuel rfl
        (cycle_at G b analysis c j m (RootTerminalMask.selected_mask G b c j m seen))
      estimate := RootTerminalMask.prefix_estimate G b c j m analysis.repeated seen }
  cycleRate _ _ _ _ _ := le_rfl
  terminalRate _ _ _ _ _ := le_rfl

end
end OwfCommit.RootScheduledAnalysis
