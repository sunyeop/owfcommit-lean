import OwfCommit.Protocol.HonestImplementation.ReplyWire

/-! Read the private tape for a variable copy number and the share repeated at that copy. The selection follows the actual product equivalence. -/
namespace OwfCommit.HonestImplementationBlocks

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

variable {X : Type} {r n m k : X → ℕ} {u : X → Word} {b : X → Bool}

theorem block (input : Fits r u) {z : ∀ x, Bits (m x * k x)}
    (Z : Computes r u (fun x => List.ofFn (z x))) (K : Computes r u (digits k))
    {i : ∀ x, Fin (m x)} (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => List.ofFn fun j : Fin (k x) => z x (finProdFinEquiv (i x,j))) := by
  apply WordAlgorithmTable.bits input K
  let p := fun j : Range k => j.1
  have h := room input K
  have V := (WordAlgorithmPair.tail h).seq (Z.restrict p)
  have J := plus h (GateArithmeticTable.index input K) (lift input K (times input K I))
  exact readBit (v := fun j => z (p j)) (i := fun j => finProdFinEquiv (i (p j),j.2)) h V J

variable (C : Copies) {i : ∀ x, Fin (C.count (n x))}

theorem receiver (input : Fits r u) {z : ∀ x, Bits (C.receiverCoins (n x))}
    (Z : Computes r u (fun x => List.ofFn (z x)))
    (K : Computes r u (digits fun x => C.receiverWidth (n x)))
    (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => List.ofFn (C.receiverTape (n x) (z x) (i x))) :=
  block (m := fun x => C.count (n x)) (z := z) (i := i) input Z K I

theorem sender (input : Fits r u) {z : ∀ x, Bits (C.senderCoins (n x))}
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b)
    (A : Computes r u (digits fun x => C.componentsPred (n x)))
    (R : Computes r u (digits fun x => C.repetitionsPred (n x)+1))
    (K : Computes r u (digits fun x => C.senderWidth (n x)))
    (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => List.ofFn (C.senderTape (n x) (z x) (i x))) ∧
      Bit r u (fun x => C.share (n x) (b x) (z x) (i x)) := by
  obtain ⟨O,S⟩ := HonestImplementationSplit.split
    (b := fun x => C.count (n x) * C.senderWidth (n x)) (v := z) input A Z
  have H := HonestImplementationBits.shares (y := fun x => C.other (n x) (z x)) input B O
  have P := HonestImplementationSlots.position C (j := i) input R I
  exact ⟨block (m := fun x => C.count (n x)) (i := i) input S K I,
    readBit (i := fun x => (C.pair (n x) (i x)).1) input H P⟩

end OwfCommit.HonestImplementationBlocks
