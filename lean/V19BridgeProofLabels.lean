import V19BridgeProofView
import V19BridgeProofReadback
import V19BridgeProofGrow
import V19ProbeProofLoadEmit

/-! Compile the terminal view. The two classical routines are given a full basis bit vector after the unchanged request. The physical observer receives a binary natural and reconstructs this vector. -/
namespace OwfCommit.V19BridgeProofLabels

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19BridgeProofJobs (WritesLast Outcome gateBytes)
open V19BridgeProofReadback (address restore)
open V19BridgeProofView (last)
open V19BridgeProofOutput (copy output)
open V19BridgeProofPrepare (direct)
open V19GateStream (rawStep encodeStep)
open V19DecodeProofBlock (Fields)
open V19DecodeProofWalk (Steps)
open V19DecodeProofList (Commands)
open V19RoutineProofSequence (serial)
open V19RoutineProofList (concatenate)
open V19CircuitProofTable (room)
open V19ProbeProofLoad (load_emit)
open V19FiniteGateSet (basis)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable {X : Type} {r n p : X → ℕ} {u c : X → Word} {t : X → Transcript}

theorem copy_bits (input : Fits r u) (P : Computes r u (digits p)) :
    Commands r u (fun x => (copy (p x)).map rawStep) := by
  apply load_emit (address := fun _ i => .inr i) input P P
  exact plus (room input P) (V19CircuitProofTable.index input P) (number (room input P) 2)

theorem read_bits (w : ∀ x, Steps (p x)) (input : Fits r u)
    (P : Computes r u (digits p)) (W : Commands r u (fun x => (w x).map rawStep)) :
    Computes r u (fun x => (output (w x)).encode) := by
  have F : Fields r u (fun x => (output (w x)).description) := by
    refine ⟨plus input P P,?_,literal input [false],literal input [false]⟩
    apply (concatenate input W (copy_bits input P)).output
    intro x
    change serial encodeStep _ = serial encodeStep
      ((V19CHVStartupWirePadding.padWord (p x) (w x) ++ copy (p x)).map rawStep)
    rw [List.map_append,V19BridgeProofGrow.pad_raw]
  exact F.bytes input

theorem prepare_bits (w : ∀ x, Steps (p x)) (input : Fits r u)
    (P : Computes r u (digits p)) (W : Commands r u (fun x => (w x).map rawStep)) :
    Computes r u (fun x => (direct (w x)).encode) := by
  have F : Fields r u (fun x => (direct (w x)).description) :=
    ⟨P,W,literal input [false],literal input [false]⟩
  exact F.bytes input

local notation "data" => gateBytes n t c

theorem generated (prepare read : ∀ x, Steps (p x)) (label : ∀ x, Fin (2^p x) → Word)
    (accept : ∀ x, Fin (2^p x) → Bool) (input : Fits n data)
    (P : Computes n data (digits p))
    (A : Commands n data (fun x => (prepare x).map rawStep))
    (B : Commands n data (fun x => (read x).map rawStep))
    (L : Computes (fun i : Outcome p => n i.1) (address data p) (fun i => label i.1 i.2))
    (Y : Computes (fun i : Outcome p => n i.1) (address data p) (fun i => [accept i.1 i.2])) :
    WritesLast n t c (fun x => last (p x) (prepare x) (read x) (label x) (accept x)) := by
  have U := restore input P
  exact ⟨prepare_bits prepare input P A,read_bits read input P B,U.seq Y,U.seq L⟩

end OwfCommit.V19BridgeProofLabels
