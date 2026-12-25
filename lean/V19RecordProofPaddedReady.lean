import V19RecordProofPadded
import V19RecordProofNative

/-! Prefix preparation and trajectory laws on the common slot register. -/
namespace OwfCommit.V19RecordProofPadded

open V19RecordProofConcrete (parameters)
open V19FlowProofExtend (extend)
open V19SlotProofValid (start size)
open ClassicalInteraction NativeSenderOpening ProverInstruments V19PublicKey
open V19FlowProofPlan V19RecordProofSetup V19RecordProofNative V19RecordProofDriver
open V19ResponderProofMass V19SendProofPlan
open V19GaugeProof (Run)
open V19UniformSender (width memory interpreter)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
  (P : BitProtocol) (A : V19UniformSender.Program)

local notation "G" => parameters I f n h sign a P A
local notation "S" => V19Grid.schedule I.wire f

variable (b j g : ℕ) {k s l r : ℕ} (bound : A.gates.fuel n ≤ k)
  (U : Routines (parameters I f n h sign a P A) b (width A n+j+2+(g+2)) k s l r)


open V19RecordProofErase V19ResponderProofDriver

local notation "e" => embed I f n h sign a P A j g
local notation "Q" => installed G b
local notation "O" => operations I f n h sign a P A b j g bound U
local notation "H" => (V19PublicTheorem.protocol I.wire f).rounds n

def ready (c : Fin ((S).componentsPred n+1)) (ok : Operational G b e U c) :
    Ready (driver Q c O) (data Q c) (projected Q c) H :=
  V19RecordProofNative.ready G b (pieces I f n h sign a P A b j g bound U) e c
    (valid I f n h sign a P A b j g bound U c ok)

theorem seed (c : Fin ((S).componentsPred n+1)) (ok : Operational G b e U c) :
    Starts ((ready I f n h sign a P A b j g bound U c ok).rel 0) (Q).circuit.initial
      (setup n A j g k) 1 :=
  starts I f n h sign a P A b j g (k := k)

end
end OwfCommit.V19RecordProofPadded
