import OwfCommit.Protocol.HonestImplementation.Receiver
import OwfCommit.Protocol.HonestImplementation.RevealWire

/-! Compute the sender's local messages and opening for a variable grid entry and repetition. -/
namespace OwfCommit.HonestImplementationCopySender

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
set_option maxHeartbeats 800000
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
variable {z : ∀ x, Bits ((ProtocolGrid.schedule I.wire f).copies.senderCoins (n x))}

include hf C W in
theorem singleCopy (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b)
    (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Computes r u (fun x => ((M).selectedCode (n x) (j x)).send
      ((M).share (n x) (b x) (z x) (j x))
      ((M).senderTape (n x) (z x) (j x)) ((M).readCopy (n x) (t x) (j x))) ∧
    Computes r u (fun x => ((M).selectedCode (n x) (j x)).reveal
      ((M).share (n x) (b x) (z x) (j x))
      ((M).senderTape (n x) (z x) (j x)) ((M).readCopy (n x) (t x) (j x))) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  have L := HonestImplementationSlots.history M (j := j) input P₀ cal.span J
  obtain ⟨K,U⟩ := HonestImplementationBlocks.sender M (n := n) (i := j) (z := z) input Z B
    cal.components cal.repetitions cal.sendWidth J
  let i := fun x => ((M).pair (n x) (j x)).1
  have pos := HonestImplementationSlots.position M (j := j) input cal.repetitions J
  have Q := WordAlgorithmWidth.invoke W input N
  have root : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1) :=
    numEq D.widths.root (fun x => congrArg Nat.succ (ProtocolGrid.inputPred_eq I.wire f (n x)))
  have G := HonestImplementationTileGrid.build I.wire f (i := i) input N Q root normal pos
  have Cert := fun x => HonestImplementationAdapt.scheduled I.wire f (n x) (normal x)
    (i x) ((M).pair (n x) (j x)).2
  let coins := fun x => (M).senderTape (n x) (z x) (j x)
  obtain ⟨_,_,R₀⟩ := HonestImplementationSplit.sender (S := fun x => (A).setup (n x))
    (s := fun x => (A).treeSender (n x)) (v := coins) input D.widths K
  have R₁ := HonestImplementationLoaded.load (z := fun x => ((A).setup (n x)).senderTreeTape (coins x))
    input D.engine N (maximum input N Q) cal.root G Cert R₀
  exact HonestImplementationRevealWire.copy (S := fun x => (A).setup (n x))
    (s := fun x => (A).treeSender (n x)) (z := coins) input D R₁ L U K

end OwfCommit.HonestImplementationCopySender
