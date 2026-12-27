import OwfCommit.Protocol.HonestImplementation.Wire
import OwfCommit.Protocol.HonestImplementation.Stop

/-! One finite verifier machine for every input length, every transcript and every opening, including malformed wire strings. -/
namespace OwfCommit.HonestImplementationVerifier

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open HonestImplementationCases (Bit)
open UniformWordMachine (Machine)
open HonestImplementationWire (Verifies Sends Replies Opens Implementation)
open PublicHashKey IndexedWireHash
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Query where
  n : ℕ
  t : Transcript
  b : Bool
  w : Word

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

theorem verifier
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) :
    ∃ M : Machine, Verifies (PublicTheorem.protocol I.wire f) M := by
  let P := PublicTheorem.protocol I.wire f
  let v := fun q : Query => [P.verify q.n q.t q.b q.w]
  have D : ∀ {r : Query → ℕ} {u : Query → Word},
      HonestImplementationWire.Input r u Query.n Query.t Query.b (fun _ => []) Query.w → Computes r u v := by
    intro r u K
    exact HonestImplementationStop.verify hf C W K.fit K.security K.trace K.argument K.bit
  obtain ⟨M,ok⟩ := HonestImplementationWire.compile D
  exact ⟨M,fun n t b w => ok ⟨n,t,b,w⟩⟩

end OwfCommit.HonestImplementationVerifier
