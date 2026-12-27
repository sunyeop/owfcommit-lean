import OwfCommit.Protocol.HonestImplementation.Current
import OwfCommit.Protocol.HonestImplementation.Verifier

/-! One finite receiver machine for the full public protocol, with arbitrary history and sender message. -/
namespace OwfCommit.HonestImplementationReceiver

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

set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => ExchangeGrammar.rule I.wire f
local notation "P" => PublicTheorem.protocol I.wire f

attribute [local irreducible] ProtocolGrid.schedule
variable {z : ∀ x, Bits ((ProtocolGrid.schedule I.wire f).copies.receiverCoins (n x))}

include hf C W in
theorem singleCopy (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (V : Computes r u w)
    (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Computes r u (fun x => ((M).selectedCode (n x) (j x)).reply
      ((M).receiverTape (n x) (z x) (j x)) ((M).readCopy (n x) (t x) (j x)) (w x)) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  have L := HonestImplementationSlots.history M (j := j) input P₀ cal.span J
  have K := HonestImplementationBlocks.receiver M (n := n) (i := j) (z := z) input Z cal.recvWidth J
  have pos := HonestImplementationSlots.position M (j := j) input cal.repetitions J
  have B := HonestImplementationTraverse.scheduled (f := f) C W input N normal
    (i := fun x => ((M).pair (n x) (j x)).1) pos
  have Cert := fun x => HonestImplementationResponse.scheduled I.wire f (n x) (normal x)
    ((M).pair (n x) (j x)).1 ((M).pair (n x) (j x)).2
  exact HonestImplementationReplyWire.reply (S := fun x => (A).setup (n x)) (d := fun x => (A).treeReceiver (n x)) (z := fun x => (M).receiverTape (n x) (z x) (j x))
    input D ⟨⟨_,B,Cert⟩⟩ K L V

include hf C W in
theorem copiesReply (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (V : Computes r u w)
    (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x) :
    Computes r u (fun x => (M).replyCopy (n x) (z x) (t x) (w x)) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have J := WordAlgorithmSum.floor input (sizeOfTrace input P₀) cal.span
  apply HonestImplementationCurrent.select input J cal.count
    (g := fun x j => ((M).selectedCode (n x) j).reply ((M).receiverTape (n x) (z x) j)
      ((M).readCopy (n x) (t x) j) (w x))
  intro Y p j K
  exact singleCopy hf C W (n := fun y => n (p y)) (z := fun y => z (p y)) (j := j)
    (Poly.restrict input p) (N.restrict p) (P₀.restrict p) (Z.restrict p) (V.restrict p)
    (fun y => normal (p y)) K

include hf C W in
theorem reply (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (V : Computes r u w) :
    Computes r u (fun x => (P).reply (n x) (z x) (t x) (w x)) := by
  have L := HonestImplementationStop.valid hf C W input N P₀
  have E := HonestImplementationNext.sender hf C W input N P₀ V
  have B : Computes r u (fun x => (M).protocol.reply (n x) (z x) (t x) (w x)) := by
    apply HonestImplementationCurrent.mode I.wire f input N (literal input [])
      (w := fun x => (M).replyCopy (n x) (z x) (t x) (w x))
    intro Y p good
    exact copiesReply hf C W (n := fun y => n (p y)) (z := fun y => z (p y))
      (Poly.restrict input p) (N.restrict p) (P₀.restrict p) (Z.restrict p) (V.restrict p) good
  exact byBit input (both input L E) B (literal input [])

structure Query (protocol : BitProtocol) where
  n : ℕ
  t : Transcript
  z : Bits (protocol.receiverCoins n)
  w : Word

include hf C W in
theorem receiver : ∃ Q : UniformWordMachine.Machine, HonestImplementationWire.Replies P Q := by
  let v := fun q : Query P => (P).reply q.n q.z q.t q.w
  have D : ∀ {r : Query P → ℕ} {u : Query P → Word},
      HonestImplementationWire.Input r u Query.n Query.t (fun _ => false)
        (fun q => List.ofFn q.z) Query.w → Computes r u v := by
    intro r u K
    exact reply hf C W (z := fun q => q.z) K.fit K.security K.trace K.tape K.argument
  obtain ⟨Q,ok⟩ := HonestImplementationWire.compile D
  exact ⟨Q,fun n z t w => ok ⟨n,t,z,w⟩⟩

end OwfCommit.HonestImplementationReceiver
