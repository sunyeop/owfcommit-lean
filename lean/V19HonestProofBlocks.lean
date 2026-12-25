import V19HonestProofReplyWire

/-! Read the private tape for a variable copy number and the share repeated at that copy. The selection follows the actual product equivalence. -/
namespace OwfCommit.V19HonestProofBlocks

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

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n m k : X → ℕ} {u : X → Word} {b : X → Bool}

theorem block (input : Fits r u) {z : ∀ x, Bits (m x * k x)}
    (Z : Computes r u (fun x => List.ofFn (z x))) (K : Computes r u (digits k))
    {i : ∀ x, Fin (m x)} (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => List.ofFn fun j : Fin (k x) => z x (finProdFinEquiv (i x,j))) := by
  apply V19RoutineProofTable.bits input K
  let p := fun j : Range k => j.1
  have h := room input K
  have V := (V19RoutineProofPair.tail h).seq (Z.restrict p)
  have J := plus h (V19CircuitProofTable.index input K) (lift input K (times input K I))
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
  obtain ⟨O,S⟩ := V19HonestProofSplit.split
    (b := fun x => C.count (n x) * C.senderWidth (n x)) (v := z) input A Z
  have H := V19HonestProofBits.shares (y := fun x => C.other (n x) (z x)) input B O
  have P := V19HonestProofSlots.position C (j := i) input R I
  exact ⟨block (m := fun x => C.count (n x)) (i := i) input S K I,
    readBit (i := fun x => (C.pair (n x) (i x)).1) input H P⟩

end OwfCommit.V19HonestProofBlocks
