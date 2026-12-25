import V19BridgeProofSeed
import V19BridgeProofWriter
import V19BridgeProofJobs

/-! Regenerate padded first-call code from the serialized block and a routine computing the extra width. The measured label alphabet is unchanged. -/
namespace OwfCommit.V19BridgeProofReserve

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
open V19BridgeProofFields V19BridgeProofQuery
open V19SharedOpeningProgram (Hardware guarded)
open V19SharedOpening (observe decodeReport)
open V19RoutineProofTotal (output)
open V19UniformSender (memory width Query)
open V19BridgeProofDispatch (Tag eitherFits)
open V19RoutineProofPredicate (branch Checks)
open V19RoutineProofEqual (words)
open V19BridgeProofInstall (guard_observe eval_output)
open V19BridgeProofCode (Boot Last payload)
open V19BridgeProofBuilt (FirstReady LastReady seen)
open V19BridgeProofSelect (Job)
open V19GateStream (unary)
open V19BridgeProofInstall (label_length)
open V19BridgeProofJobs (WritesBoot unary_room)
open V19BridgeProofSeed (add pad)
open V19DecodeProofBlock (typed)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (instructions cast_raw)
open V19GateStream (encodeStep)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable {X : Type} {r p k : X → ℕ} {u : X → Word}

theorem raw {p : ℕ} (a : V19BridgeProofCode.Block p) :
    instructions a.word = a.description.raw.forward := by
  change ((pow_add 2 p a.env) ▸ a.steps : List (SimulatorCost.Step V19FiniteGateSet.gates
    (2^p*2^a.env))).map V19DecodeProofLoad.raw = _
  rw [cast_raw]
  rfl

theorem padded (a : ∀ x, V19BridgeProofCode.Block (p x)) (input : Fits r u)
    (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (V : Computes r u (fun x => (a x).encode)) :
    Computes r u (fun x => (pad (a x) (k x)).encode) := by
  have fields := typed input V (b := fun x => (a x).description)
    (fun _ => V19GateStream.decode_encode _)
  have e : Computes r u (digits fun x => (a x).env) :=
    numEq (minus input fields.qubits P) (fun _ => Nat.add_sub_cancel_left _ _)
  have gen : Commands r u (fun x => instructions (a x).word) :=
    fields.forward.output fun x => congrArg (V19RoutineProofSequence.serial encodeStep) (raw (a x)).symm
  exact (V19BridgeProofWriter.widened (p := p) (k := k) (W := fun x => (a x).word)
    input P K e gen).bytes input

theorem boot (b : ∀ x, Boot (p x)) (w : WritesBoot r b)
    (K : Computes r (fun x => unary (r x)) (digits k)) :
    WritesBoot r (fun x => add (b x) (k x)) := by
  have input := unary_room r
  obtain ⟨P,V⟩ := parameter input w.source
  have dim := V19DecodeProofField.unary input (plus input P K)
  exact ⟨cat input dim (padded (fun x => (b x).seed) input P K V),
    padded (fun x => (b x).first) input P K w.first,w.observe⟩

end OwfCommit.V19BridgeProofReserve
