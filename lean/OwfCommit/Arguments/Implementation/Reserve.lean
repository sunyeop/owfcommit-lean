import OwfCommit.Arguments.Implementation.Seed
import OwfCommit.Arguments.Implementation.Writer
import OwfCommit.Arguments.Implementation.Jobs

/-! Regenerate padded first-call code from the serialized block and a routine computing the extra width. The measured label alphabet is unchanged. -/
namespace OwfCommit.ArgumentImplementationReserve

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open ArgumentImplementationFields ArgumentImplementationQuery
open SharedOpeningProgram (Hardware guarded)
open SharedOpening (observe decodeReport)
open WordAlgorithmTotal (output)
open SenderMachine (memory width Query)
open ArgumentImplementationDispatch (Tag eitherFits)
open WordAlgorithmPredicate (branch Checks)
open WordAlgorithmEqual (words)
open ArgumentImplementationInstall (guard_observe eval_output)
open ArgumentImplementationCode (Boot Last payload)
open ArgumentImplementationBuilt (FirstReady LastReady seen)
open ArgumentImplementationSelect (Job)
open GateStream (unary)
open ArgumentImplementationInstall (label_length)
open ArgumentImplementationJobs (WritesBoot unary_room)
open ArgumentImplementationSeed (add pad)
open VerifierInputBlock (typed)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions cast_raw)
open GateStream (encodeStep)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable {X : Type} {r p k : X → ℕ} {u : X → Word}

theorem raw {p : ℕ} (a : ArgumentImplementationCode.Block p) :
    instructions a.word = a.description.raw.forward := by
  change ((pow_add 2 p a.env) ▸ a.steps : List (SimulatorCost.Step FiniteGateSet.gates
    (2^p*2^a.env))).map VerifierInputLoad.raw = _
  rw [cast_raw]
  rfl

theorem padded (a : ∀ x, ArgumentImplementationCode.Block (p x)) (input : Fits r u)
    (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (V : Computes r u (fun x => (a x).encode)) :
    Computes r u (fun x => (pad (a x) (k x)).encode) := by
  have fields := typed input V (b := fun x => (a x).description)
    (fun _ => GateStream.decode_encode _)
  have e : Computes r u (digits fun x => (a x).env) :=
    numEq (minus input fields.qubits P) (fun _ => Nat.add_sub_cancel_left _ _)
  have gen : Commands r u (fun x => instructions (a x).word) :=
    fields.forward.output fun x => congrArg (WordAlgorithmSequence.serial encodeStep) (raw (a x)).symm
  exact (ArgumentImplementationWriter.widened (p := p) (k := k) (W := fun x => (a x).word)
    input P K e gen).bytes input

theorem boot (b : ∀ x, Boot (p x)) (w : WritesBoot r b)
    (K : Computes r (fun x => unary (r x)) (digits k)) :
    WritesBoot r (fun x => add (b x) (k x)) := by
  have input := unary_room r
  obtain ⟨P,V⟩ := parameter input w.source
  have dim := VerifierInputField.unary input (plus input P K)
  exact ⟨cat input dim (padded (fun x => (b x).seed) input P K V),
    padded (fun x => (b x).first) input P K w.first,w.observe⟩

end OwfCommit.ArgumentImplementationReserve
