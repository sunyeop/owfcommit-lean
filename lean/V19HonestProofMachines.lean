import V19HonestProofSender

/-! A single finite instruction table for each of the four public protocol operations at all lengths. -/
namespace OwfCommit.V19HonestProofMachines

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
open V19HonestProofCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open V19HonestProofPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open V19HonestProofEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open V19HonestProofHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open V19HonestProofPublic (original root)
open V19HonestProofView (later)
open V19HonestProofCodec (Canonical)
open V19HonestProofStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open V19HonestProofGuard (Blueprint)
open V19PublicKey V19IndexedWireHash
open SharedCommitment (Copies)
open V19HonestProofShares (Sound localRead shareAt consistent batch decision)
open V19HonestProofSetup (Ready)
open V19HonestProofPrograms (Calendar)
open V19HonestProofSlots (slot position start)
open V19HonestProofShort (bit_eq)
open V19HonestProofWire (Opens Sends Implementation)
open V19UniformWordMachine (Machine)
set_option quotPrecheck false
set_option maxHeartbeats 155000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2300


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => V19Abort.rule I.wire f
local notation "P" => V19PublicTheorem.protocol I.wire f

attribute [local irreducible] V19Grid.schedule

structure Query (protocol : BitProtocol) where
  n : ℕ
  t : Transcript
  b : Bool
  z : Bits (protocol.senderCoins n)

include hf C W in
theorem sender : ∃ Q : Machine, Sends P Q := by
  let v := fun q : Query P => (P).send q.n q.b q.z q.t
  have D : ∀ {r : Query P → ℕ} {u : Query P → Word},
      V19HonestProofWire.Input r u Query.n Query.t Query.b (fun q => List.ofFn q.z)
        (fun _ => []) → Computes r u v := by
    intro r u K
    exact V19HonestProofSender.send hf C W (X := Query P) (n := Query.n) (t := Query.t) (b := Query.b)
      (z := fun q => q.z) K.fit K.security K.trace K.tape K.bit
  obtain ⟨Q,ok⟩ := V19HonestProofWire.compile D
  exact ⟨Q,fun n b z t => ok ⟨n,t,b,z⟩⟩

include hf C W in
theorem opening : ∃ Q : Machine, Opens P Q := by
  let v := fun q : Query P => (P).openBit q.n q.b q.z q.t
  have D : ∀ {r : Query P → ℕ} {u : Query P → Word},
      V19HonestProofWire.Input r u Query.n Query.t Query.b (fun q => List.ofFn q.z)
        (fun _ => []) → Computes r u v := by
    intro r u K
    exact V19HonestProofSender.reveal hf C W (X := Query P) (n := Query.n) (t := Query.t) (b := Query.b)
      (z := fun q => q.z) K.fit K.security K.trace K.tape K.bit
  obtain ⟨Q,ok⟩ := V19HonestProofWire.compile D
  exact ⟨Q,fun n b z t => ok ⟨n,t,b,z⟩⟩

include hf C W in
theorem machines : Nonempty (Implementation P) := by
  obtain ⟨S,hs⟩ := sender hf C W
  obtain ⟨O,ho⟩ := opening hf C W
  obtain ⟨Q,hq⟩ := V19HonestProofReceiver.receiver hf C W
  obtain ⟨V,hv⟩ := V19HonestProofVerifier.verifier hf C W
  exact ⟨⟨S,Q,O,V,hs,hq,ho,hv⟩⟩

include hf C W in
noncomputable def implementation : Implementation P :=
  Classical.choice (machines hf C W)

end OwfCommit.V19HonestProofMachines
