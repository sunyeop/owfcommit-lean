import OwfCommit.Protocol.HonestImplementation.Route

/-! One copy's full receiver action for any transcript and sender message. Success of a checked disclosure is evaluated before answering. -/
namespace OwfCommit.HonestImplementationReplyWire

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
open HonestImplementationRules (size_flag)
open HonestImplementationTraverse (Traversal)
open HonestImplementationReplies (response)
open NativeTape (Reader)
open HonestImplementationResponse (Source)
open HonestImplementationRoute (route dispatch optional offset secondPartData)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked from OwfCommit.Commitment.TwoPhaseCommitment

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
  apply optional input (HonestImplementationHeaders.parse input D.widths P)
  intro Y p g e
  have h := Poly.restrict input p
  have A := D.sub p
  have L := P.restrict p
  have V := M.restrict p
  have G := HonestImplementationHeaders.unpack h A.widths L e
  exact byBit h G.phase (HonestImplementationChecked.checked h A G L V)
    (HonestImplementationPacket.masked h A.widths V)

theorem lateProgram (input : Fits r u) (D : Ready r u S T) (R : Source r u T)
    (Z : Computes r u (fun x => List.ofFn ((S x).receiverTreeTape (z x)))) (P : History r u t)
    (m : X → Word) :
    Computes r u (fun x => late (S x) (T x) (z x) (t x) (m x)) := by
  unfold late
  refine iteWord input (natLt input (offset input D.widths P) D.widths.second) ?_ (literal input [])
  apply optional input (HonestImplementationRecorded.accepted input D P)
  intro Y p g _
  have h := Poly.restrict input p
  have L := secondPartData input D.widths P
  exact HonestImplementationResponse.second h (R.sub p) (Z.restrict p) (L.restrict p)
    (fun y => (g y).2) (fun y => m (p y))

theorem reply (input : Fits r u) (D : Ready r u S T) (R : Source r u T)
    (Z : Computes r u (fun x => List.ofFn (z x))) (P : History r u t) (M : Computes r u w) :
    Computes r u (fun x => (S x).replyWire (T x) (z x) (t x) (w x)) := by
  obtain ⟨key,B,coins⟩ := HonestImplementationSplit.receiver (d := d) (v := z) input D.widths Z
  have F := HonestImplementationResponse.first input R coins P w
  have L := literal input []
  have G := byBit input (HonestImplementationPeek.test input D.widths.root M) key L
  have K := HonestImplementationHeaders.key input D.widths P
  have Y := byBit input (both input K (size_flag input M D.widths.out)) B L
  have A := ackProgram input D P M
  have E := lateProgram (z := z) input D R coins P w
  exact (dispatch input (sizeOfTrace input P) D.widths.first F G Y A E).output
    (fun _ => (formula ..).symm)

end

end OwfCommit.HonestImplementationReplyWire
