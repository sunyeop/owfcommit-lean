import OwfCommit.Extraction.TerminalLift.Terminal
import OwfCommit.Recording.Controller.Setup

/-! Specialize the two-bank lifting law to the scheduled recorder and its
actual reflection. The original terminal plan and clock remain unchanged. -/
namespace OwfCommit.TerminalLift

open Matrix ClassicalInteraction PublicHashKey
open UniformCollisionReadout KeyInjection
open MeasuredProgramPlan ResponseSamplerLink
open RecorderControllerSetup (rel outer used)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyPublicRecorder.trialPred
  OwfCommit.HeavyPublicRecorder.stopPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "T" => (OwfCommit.HeavyPublicRecorder.stopPred I f n a + 1)
local notation "W" => (OwfCommit.HeavyPublicRecorder.trialPred I f n a + 1)
local notation "Bank" => HeavyBankSize.capacity I f n T
local notation "Q₀" => RecorderControllerSetup.installed G b
local notation "pos" => OwfCommit.PublicModel.positive I f h

theorem installed {D k finish : ℕ}
    (pad : Operator D →ₗ[ℂ] Operator G.circuit.memory) (step : ℕ)
    (i : Fin ((S).copies.count n)) (small : Fin G.circuit.memory) (large : Fin (Q₀).circuit.memory)
    (tape : Tape S n) (x : Bits (F.width n)) (entry : Option (Bits (F.width n)))
    (t : Transcript) (ctrl : G.circuit.Control) (Q : Plan (Option (Bits (F.width n))) D k)
    (ok : Final (fun U V => U = pad V) Q finish
      (terminalCode I f G.circuit R n i G.reflects sign pos small tape x entry t ctrl)) :
    Final (rel G b pad step) Q finish
      (terminalCode I f (Q₀).circuit R n i (Q₀).reflects sign pos large tape x entry t ctrl) :=
  terminal I f G.circuit R n i G.reflects sign pos (G.trial none) W G.rootRef G.rootReference
    (outer G b) Bank G.sourceRef G.sourceReference (used G b step) pad
    small G.blank large tape x entry t ctrl Q ok

end
end OwfCommit.TerminalLift
