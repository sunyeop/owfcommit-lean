import V19FinishProofReadyOps
import V19FinishProofReadyBridge

/-! Specialize the ready terminal via equality of its operations,
leaving all physical dimensions and the decoded opening unchanged. -/

namespace OwfCommit.V19FinishProofReady
open V19FinishProof
open V19HeavySlotRotation V19HeavyHistoryWorkspace V19RetainedWorkspace
open ClassicalInteraction Matrix V19FlowProofPlan V19ResponderProofLocal
open V19MotionProof
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19RecordProofSetup V19RecordProofNative V19PublicKey
open V19OperationalPooledCHV NativeIHSource InteractiveHashing

attribute [local irreducible] V19Grid.schedule

open V19ResponderProofEmbed (route)
open V19CHVSharedTerminal (checkedProgram)
attribute [local irreducible] V19ResponderProofEmbed.route V19CHVSharedTerminal.checkedProgram

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Bank" => V19HeavyBankSize.capacity I f n (Q).T

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (V19ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))
  (q : V19CHVWireOracle.Coordinate (installed G b).circuit)

local notation "P" => V19OperationalPooledCHV.program X c j ctx
local notation "i" => (V19MarkedDecomposition.componentCopies S n c j)
local notation "J" => V19RecordProofNative.trial G b i q.1 q.2
local notation "E" => ((X).estimate i q.1 q.2)
local notation "T" => checkedSlot G b c j ctx θ p τ q
local notation "R₁" => cyclic J Bank G.sourceRef T E

local instance : Nonempty (Fin (2^V19SourceExtraction.fingerprintBits (d n) b)) :=
  ⟨⟨0,by positivity⟩⟩

theorem endpoint_eq (target : Bits (V19Parameters.output n 0+V19SourceExtraction.pivots n (d n))) :
    endpoint G b c j ctx θ p τ q target =
      route (checkedProgram R₁ p.site (fun z => decide (lookupIndex (P).index τ z = target))
        true p.schedule p.slots.1 p.slots.2)
        (Option.map fun y => localWitness G b c j p q (focus J Bank G.sourceRef y.2.2)) := by
  exact V19FinishProofReadyBridge.bridge G b c j ctx θ p τ q
    (V19FinishProofReadyOps.operations G b c j ctx θ p τ q)
    (V19FinishProofReadyOps.alive G b c j ctx θ p τ q)
    (V19FinishProofReadyOps.witness G b c j p q) target

end
end OwfCommit.V19FinishProofReady
