import V19RecordProofGauges
import V19TargetProofFresh

/-! Assemble the two active local controllers into the table interface. -/
namespace OwfCommit.V19RecordProofGauges

open V19RecordProofSetup V19RecordProofNative V19RecordProofUniform
open V19TargetProofFreshCycle (Available)
open ClassicalInteraction V19StackProofCode V19RoutineProofCalc
open V19RecordProofErase V19RecordProofDriver V19ResponderProofData
open V19ResponderProofCodec (Codec)
open V19ResponderProofClock (Clock)
open V19RoutineProofHistory (History)
open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
open V19TargetProofMatrix (Num)
open V19RecordProofCodec (encode row)
open V19FlowProofPlan (Plan)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {X : Type} {r n a b D k N z g l w : X → ℕ} {u : X → Word}
  {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool}
  (G : ∀ x, V19RootScheduledSetup.Parameters I f (n x) (normal x) (sign x) (a x))
  (c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1))
  (P : ∀ x, Pieces (G x) (b x) (D x) (k x) (g x) (w x) (l x) (z x))
  (ctrl : ∀ x, (G x).circuit.Control → Word)

local notation "S" => V19Grid.schedule I.wire f
local notation "Q" => (fun x => installed (G x) (b x))


theorem reads (P₀ : Num r u D) (K : Num r u k) (B : Num r u (fun x => F.width (n x)))
    (W : Num r u (fun x => (Q x).W)) (L : Num r u l) (Z : Num r u z)
    (active : Gauges G c P ctrl r u N) :
    Reads Q c (fun x => stages (G x) (b x) (P x)) ctrl r u N where
  capture := pre G c P ctrl active
  post := by
    intro Y s v p j t m z i A early J T M U eq I'
    obtain ⟨enc,estimate,repair⟩ := active.post p j t m z i A early J T M U eq I'
    exact V19TargetProofFresh.live (F := F) (n := fun y => n (p y))
      (fun y => (P (p y)).estimate (j y) (t y) (m y) (z y) (i y))
      (fun y => (P (p y)).repair (j y) (t y) (m y) (z y) (i y))
      (fun y => (P (p y)).power) (fun y => (P (p y)).fit) A.fit
      (A.get P₀) (A.get K) (A.get B) (A.get W) (A.get L) (A.get Z) estimate repair

end
end OwfCommit.V19RecordProofGauges
