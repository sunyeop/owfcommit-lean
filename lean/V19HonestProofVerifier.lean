import V19HonestProofWire
import V19HonestProofStop

/-! One finite verifier machine for every input length, every transcript and every opening, including malformed wire strings. -/
namespace OwfCommit.V19HonestProofVerifier

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19HonestProofPrimitives (Ops)
open V19HonestProofCases (Bit)
open V19UniformWordMachine (Machine)
open V19HonestProofWire (Verifies Sends Replies Opens Implementation)
open V19PublicKey V19IndexedWireHash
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
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) :
    ∃ M : Machine, Verifies (V19PublicTheorem.protocol I.wire f) M := by
  let P := V19PublicTheorem.protocol I.wire f
  let v := fun q : Query => [P.verify q.n q.t q.b q.w]
  have D : ∀ {r : Query → ℕ} {u : Query → Word},
      V19HonestProofWire.Input r u Query.n Query.t Query.b (fun _ => []) Query.w → Computes r u v := by
    intro r u K
    exact V19HonestProofStop.verify hf C W K.fit K.security K.trace K.argument K.bit
  obtain ⟨M,ok⟩ := V19HonestProofWire.compile D
  exact ⟨M,fun n t b w => ok ⟨n,t,b,w⟩⟩

end OwfCommit.V19HonestProofVerifier
