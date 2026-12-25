import V19HonestProofRoute

/-! One copy's full receiver action for any transcript and sender message. Success of a checked disclosure is evaluated before answering. -/
namespace OwfCommit.V19HonestProofReplyWire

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
open V19HonestProofRules (size_flag)
open V19HonestProofTraverse (Traversal)
open V19HonestProofReplies (response)
open NativeTape (Reader)
open V19HonestProofResponse (Source)
open V19HonestProofRoute (route dispatch optional offset secondPartData)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked from TwoPhaseCommitment

section Single
variable {H : Primitives} {n a b s d : ℕ} (S : CopySetup H n)
    (T : TreeCode H n a b s d)

def ack (t : Transcript) (m : Word) := ((S.parseHeader (r₁ := a) t).map fun h =>
  if h.second then [(S.checkedFirst T t h m).isSome] else [(OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked S m).isSome]).getD []

def late (v : Bits (S.receiverCoins d)) (t : Transcript) (m : Word) :=
  if t.length-a-3 < b then
    ((S.recordedFirst T t).map fun z => T.secondReply (S.receiverTreeTape v) z.2
      (secondPart (r₁ := a) (r₂ := b) t) m).getD []
  else []

theorem formula (v : Bits (S.receiverCoins d)) (t : Transcript) (m : Word) :
    S.replyWire T v t m =
    route t.length a (T.firstReply (S.receiverTreeTape v) t m)
      (if (decodeBits (n+1) m).isSome then List.ofFn (S.key v) else [])
      (if (S.maskKey (r₁ := a) t).isSome && (m.length == S.outputWidth) then [S.branch v] else [])
      (ack S T t m) (late S T v t m) := by
  unfold CopySetup.replyWire route late ack
  split
  · rfl
  · rcases t.length-a with _|(_|(_|k)) <;> rfl
end Single

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}
    {z : ∀ x, Bits ((S x).receiverCoins (d x))}

theorem ackProgram (input : Fits r u) (D : Ready r u S T)
    (P : History r u t) (M : Computes r u w) :
    Computes r u (fun x => ack (S x) (T x) (t x) (w x)) := by
  unfold ack
  apply optional input (V19HonestProofHeaders.parse input D.widths P)
  intro Y p g e
  have h := Poly.restrict input p
  have A := D.sub p
  have L := P.restrict p
  have V := M.restrict p
  have G := V19HonestProofHeaders.unpack h A.widths L e
  exact byBit h G.phase (V19HonestProofChecked.checked h A G L V)
    (V19HonestProofPacket.masked h A.widths V)

theorem lateProgram (input : Fits r u) (D : Ready r u S T) (R : Source r u T)
    (Z : Computes r u (fun x => List.ofFn ((S x).receiverTreeTape (z x)))) (P : History r u t)
    (m : X → Word) :
    Computes r u (fun x => late (S x) (T x) (z x) (t x) (m x)) := by
  unfold late
  refine iteWord input (natLt input (offset input D.widths P) D.widths.second) ?_ (literal input [])
  apply optional input (V19HonestProofRecorded.accepted input D P)
  intro Y p g _
  have h := Poly.restrict input p
  have L := secondPartData input D.widths P
  exact V19HonestProofResponse.second h (R.sub p) (Z.restrict p) (L.restrict p)
    (fun y => (g y).2) (fun y => m (p y))

theorem reply (input : Fits r u) (D : Ready r u S T) (R : Source r u T)
    (Z : Computes r u (fun x => List.ofFn (z x))) (P : History r u t) (M : Computes r u w) :
    Computes r u (fun x => (S x).replyWire (T x) (z x) (t x) (w x)) := by
  obtain ⟨key,B,coins⟩ := V19HonestProofSplit.receiver (d := d) (v := z) input D.widths Z
  have F := V19HonestProofResponse.first input R coins P w
  have L := literal input []
  have G := byBit input (V19HonestProofPeek.test input D.widths.root M) key L
  have K := V19HonestProofHeaders.key input D.widths P
  have Y := byBit input (both input K (size_flag input M D.widths.out)) B L
  have A := ackProgram input D P M
  have E := lateProgram (z := z) input D R coins P w
  exact (dispatch input (sizeOfTrace input P) D.widths.first F G Y A E).output
    (fun _ => (formula ..).symm)

end

end OwfCommit.V19HonestProofReplyWire
