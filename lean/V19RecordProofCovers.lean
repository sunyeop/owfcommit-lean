import V19RecordProofLocal
import V19RoutineProofTrace

/-! The public length bound only needs to cover actual prefix
coordinates and mask reports of the classical sender. -/
namespace OwfCommit.V19RecordProofGuard

open V19RoutineProofTrace (record)
open V19StackProofCode (Word)
open Matrix ClassicalInteraction V19RetainedWorkspace V19HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening V19HeavyWorkspaceSender
open V19FlowProofPlan V19ResponderProofLink V19RecordProofLink
open V19PublicKey V19RecordProofErase V19RecordProofDriver V19RecordProofSetup
open V19HeavyParentInstrument V19ResponderProofDriver
open V19MotionProof (Build Exact localPull ipull)
open V19GaugeProof (Run)
open V19FreshProofRead (RecordMatch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19PublicModel.positive from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "H" => (V19PublicTheorem.protocol I.wire f).rounds n
local notation "R" => V19Abort.rule I.wire f

structure Covers (ctrl : G.circuit.Control → Word) (L : ℕ) : Prop where
  tree : ∀ j, j < H → ∀ t u, (t,u) ∈ V19HeavyPrefixWorkspace.tree G.circuit S n R j →
    (record t).length ≤ L+1 ∧ (ctrl u).length ≤ L+1
  packet : ∀ j, j < H → ∀ t m u, (t,m,u) ∈ V19CommonPhysicalRoot.masks G.circuit S n R j →
    (record t).length ≤ L+1 ∧ m.length ≤ L+1 ∧ (ctrl u).length ≤ L+1

end
end OwfCommit.V19RecordProofGuard
