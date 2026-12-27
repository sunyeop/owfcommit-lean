import OwfCommit.Recording.Controller.Local
import OwfCommit.Machines.WordAlgorithms.Trace

/-! The public length bound only needs to cover actual prefix
coordinates and mask reports of the classical sender. -/
namespace OwfCommit.RecorderControllerGuard

open WordAlgorithmTrace (record)
open StackProgramCode (Word)
open Matrix ClassicalInteraction RetainedWorkspace HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening HeavyWorkspaceSender
open MeasuredProgramPlan ResponseSamplerLink RecorderControllerLink
open PublicHashKey RecorderControllerErase RecorderControllerDriver RecorderControllerSetup
open HeavyParentInstrument ResponseSamplerDriver
open RepairOperation (Build Exact localPull ipull)
open TrialSubspace (Run)
open RootCircuitRead (RecordMatch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "H" => (PublicTheorem.protocol I.wire f).rounds n
local notation "R" => ExchangeGrammar.rule I.wire f

structure Covers (ctrl : G.circuit.Control → Word) (L : ℕ) : Prop where
  tree : ∀ j, j < H → ∀ t u, (t,u) ∈ HeavyPrefixWorkspace.tree G.circuit S n R j →
    (record t).length ≤ L+1 ∧ (ctrl u).length ≤ L+1
  packet : ∀ j, j < H → ∀ t m u, (t,m,u) ∈ CommonPhysicalRoot.masks G.circuit S n R j →
    (record t).length ≤ L+1 ∧ m.length ≤ L+1 ∧ (ctrl u).length ≤ L+1

end
end OwfCommit.RecorderControllerGuard
