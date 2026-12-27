import OwfCommit.Protocol.HonestImplementation.Sender

/-! A single finite instruction table for each of the four public protocol operations at all lengths. -/
namespace OwfCommit.HonestImplementationMachines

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
open HonestImplementationCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open HonestImplementationPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open HonestImplementationEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open HonestImplementationHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open HonestImplementationPublic (original root)
open HonestImplementationView (later)
open HonestImplementationCodec (Canonical)
open HonestImplementationStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open HonestImplementationGuard (Blueprint)
open PublicHashKey IndexedWireHash
open SharedCommitment (Copies)
open HonestImplementationShares (Sound localRead shareAt consistent batch decision)
open HonestImplementationSetup (Ready)
open HonestImplementationPrograms (Calendar)
open HonestImplementationSlots (slot position start)
open HonestImplementationShort (bit_eq)
open HonestImplementationWire (Opens Sends Implementation)
open UniformWordMachine (Machine)
set_option quotPrecheck false
set_option maxHeartbeats 155000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2300


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => ExchangeGrammar.rule I.wire f
local notation "P" => PublicTheorem.protocol I.wire f

attribute [local irreducible] ProtocolGrid.schedule

structure Query (protocol : BitProtocol) where
  n : ℕ
  t : Transcript
  b : Bool
  z : Bits (protocol.senderCoins n)

include hf C W in
theorem sender : ∃ Q : Machine, Sends P Q := by
  let v := fun q : Query P => (P).send q.n q.b q.z q.t
  have D : ∀ {r : Query P → ℕ} {u : Query P → Word},
      HonestImplementationWire.Input r u Query.n Query.t Query.b (fun q => List.ofFn q.z)
        (fun _ => []) → Computes r u v := by
    intro r u K
    exact HonestImplementationSender.send hf C W (X := Query P) (n := Query.n) (t := Query.t) (b := Query.b)
      (z := fun q => q.z) K.fit K.security K.trace K.tape K.bit
  obtain ⟨Q,ok⟩ := HonestImplementationWire.compile D
  exact ⟨Q,fun n b z t => ok ⟨n,t,b,z⟩⟩

include hf C W in
theorem opening : ∃ Q : Machine, Opens P Q := by
  let v := fun q : Query P => (P).openBit q.n q.b q.z q.t
  have D : ∀ {r : Query P → ℕ} {u : Query P → Word},
      HonestImplementationWire.Input r u Query.n Query.t Query.b (fun q => List.ofFn q.z)
        (fun _ => []) → Computes r u v := by
    intro r u K
    exact HonestImplementationSender.reveal hf C W (X := Query P) (n := Query.n) (t := Query.t) (b := Query.b)
      (z := fun q => q.z) K.fit K.security K.trace K.tape K.bit
  obtain ⟨Q,ok⟩ := HonestImplementationWire.compile D
  exact ⟨Q,fun n b z t => ok ⟨n,t,b,z⟩⟩

include hf C W in
theorem machines : Nonempty (Implementation P) := by
  obtain ⟨S,hs⟩ := sender hf C W
  obtain ⟨O,ho⟩ := opening hf C W
  obtain ⟨Q,hq⟩ := HonestImplementationReceiver.receiver hf C W
  obtain ⟨V,hv⟩ := HonestImplementationVerifier.verifier hf C W
  exact ⟨⟨S,Q,O,V,hs,hq,ho,hv⟩⟩

include hf C W in
noncomputable def implementation : Implementation P :=
  Classical.choice (machines hf C W)

end OwfCommit.HonestImplementationMachines
