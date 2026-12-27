import OwfCommit.Protocol.HonestImplementation.CopySender

/-! The scheduled sender and its full vector of disclosures, including the direct mode and public abort. -/
namespace OwfCommit.HonestImplementationSender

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
theorem copiesSend (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b)
    (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x) :
    Computes r u (fun x => (M).sendCopy (n x) (b x) (z x) (t x)) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have J := WordAlgorithmSum.floor input (sizeOfTrace input P₀) cal.span
  apply HonestImplementationCurrent.select input J cal.count
    (g := fun x j => ((M).selectedCode (n x) j).send ((M).share (n x) (b x) (z x) j)
      ((M).senderTape (n x) (z x) j) ((M).readCopy (n x) (t x) j))
  intro Y p j K
  exact (HonestImplementationCopySender.singleCopy hf C W (n := fun y => n (p y))
    (z := fun y => z (p y)) (j := j) (Poly.restrict input p) (N.restrict p) (P₀.restrict p)
    (Z.restrict p) (B.restrict p) (fun y => normal (p y)) K).1

open private OwfCommit.SharedCommitment.Copies.revealCopies from OwfCommit.Commitment.SharedCommitment

include hf C W in
theorem copiesOpen (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b)
    (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x) :
    Computes r u (fun x => OwfCommit.SharedCommitment.Copies.revealCopies M (n x)
      (b x) (z x) (t x)) := by
  have cal := HonestImplementationPrograms.build f C W input N
  let k := fun x => (M).count (n x)
  let p := fun i : Range k => i.1
  have h := room input cal.count
  have V := WordAlgorithmPair.tail h
  have J := GateArithmeticTable.index input cal.count
  have E := (HonestImplementationCopySender.singleCopy hf C W (n := fun y => n (p y))
    (z := fun y => z (p y)) (j := fun i => i.2) h (V.seq (N.restrict p))
    (V.seq (P₀.restrict p)) (V.seq (Z.restrict p)) (V.seq (B.restrict p))
    (fun y => normal (p y)) J).2
  let words := fun x (j : Fin (k x)) => ((M).selectedCode (n x) j).reveal
    ((M).share (n x) (b x) (z x) j) ((M).senderTape (n x) (z x) j) ((M).readCopy (n x) (t x) j)
  have A₀ := table (f := fun x j => frame (words x j)) input cal.count (wrap h E)
  exact A₀.output (fun x => (WordAlgorithmFields.fields_eq (words x)).symm)

include hf C W in
theorem send (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b) :
    Computes r u (fun x => (P).send (n x) (b x) (z x) (t x)) := by
  have L := HonestImplementationStop.valid hf C W input N P₀
  have D : Computes r u (fun x => (M).protocol.send (n x) (b x) (z x) (t x)) := by
    apply HonestImplementationCurrent.mode I.wire f input N B
      (w := fun x => (M).sendCopy (n x) (b x) (z x) (t x))
    intro Y p ok
    exact copiesSend hf C W (n := fun y => n (p y)) (z := fun y => z (p y))
      (Poly.restrict input p) (N.restrict p) (P₀.restrict p) (Z.restrict p) (B.restrict p) ok
  exact byBit input L D (literal input [])

include hf C W in
theorem reveal (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b) :
    Computes r u (fun x => (P).openBit (n x) (b x) (z x) (t x)) := by
  have L := HonestImplementationStop.valid hf C W input N P₀
  have D : Computes r u (fun x => (M).protocol.openBit (n x) (b x) (z x) (t x)) := by
    apply HonestImplementationCurrent.mode I.wire f input N (literal input [])
      (w := fun x => OwfCommit.SharedCommitment.Copies.revealCopies M (n x) (b x) (z x) (t x))
    intro Y p ok
    exact copiesOpen hf C W (n := fun y => n (p y)) (z := fun y => z (p y))
      (Poly.restrict input p) (N.restrict p) (P₀.restrict p) (Z.restrict p) (B.restrict p) ok
  exact byBit input L D (literal input [])

end OwfCommit.HonestImplementationSender
