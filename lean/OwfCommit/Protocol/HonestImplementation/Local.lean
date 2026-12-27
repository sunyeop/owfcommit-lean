import OwfCommit.Protocol.HonestImplementation.Last

/-! Polynomial-time acceptance of both branches of a single copy. The choice, acknowledgement, and total round count are all checked. -/
namespace OwfCommit.HonestImplementationLocal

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
open HonestImplementationSetup (Ready)
open HonestImplementationCodec (first_restore second_restore)
open HonestImplementationGate (Encoded rootBits decodeFirst extract wireFirst decodeSecond afterSecond)
open TwoPhaseCommitment.CopySetup (checkedFirst recordedFirst)
open HonestImplementationChecked (checked)
open HonestImplementationRecorded (tail)
open private OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked
  OwfCommit.TwoPhaseCommitment.CopySetup.decode from OwfCommit.Commitment.TwoPhaseCommitment
open HonestImplementationDecoder (short long lastTest)
open HonestImplementationPacket (masked masked_data)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}
    {bit : X → Bool} {word : X → Word} {l : X → Transcript}

theorem get? (input : Fits r u) (L : History r u l) (J : Computes r u (digits a)) :
    Some r u (fun x => (l x)[a x]?) :=
  (natLt input J (sizeOfTrace input L)).output (by
    intro x
    by_cases h : a x < (l x).length
    · simp [h]
    · simp [h])

theorem long_result (input : Fits r u) (D : Ready r u S T) (G : Fields r u h)
    (P : History r u t) (V : Computes r u word) (L : History r u l)
    (B : Bit r u bit) (W : Computes r u w) :
    Some r u (fun x => long (S x) (T x) (t x) (h x) (word x) (l x) (bit x) (w x)) := by
  unfold long
  apply bindFlag input (checked input D G P V)
  intro Y p z hz
  have R := D.sub p
  have I := Poly.restrict input p
  have Z := extract (f := fun i => (z i).2) R (drop I (V.restrict p) R.widths.root)
    (fun i => (HonestImplementationRecorded.fields _ _ (hz i)).2)
  dsimp only
  apply bindFlag I (get? I (L.restrict p) R.widths.second)
  intro U q pair hp
  let j := fun i => p (q i)
  have J := Poly.restrict input j
  have A := D.sub j
  obtain ⟨M,K⟩ := HonestImplementationPeek.read J (L.restrict j) A.widths.second
  have eq := fun i => HonestImplementationPeek.get_of_some (hp i)
  exact HonestImplementationLast.last (h := fun i => h (j i)) (σ := fun i => (z (q i)).1)
    (f := fun i => (z (q i)).2) J A (P.restrict j) (B.restrict j) (W.restrict j) (Z.restrict q)
    (M.output (fun i => congrArg Prod.fst (eq i))) (K.output (fun i => congrArg Prod.snd (eq i)))

theorem selected (input : Fits r u) (D : Ready r u S T) (G : Fields r u h)
    (P : History r u t) (W : Computes r u w) :
    Some r u (fun x => HonestImplementationDecoder.select (S x) (T x) (t x) (h x) (w x)) := by
  have L := tailPart input (tailPart input P D.widths.first) (number input 2)
  obtain ⟨V,A⟩ := HonestImplementationPeek.read input L (number input 0)
  have R := tailPart input L (number input 1)
  have B := HonestImplementationPeek.at_head input W
  have Y := drop input W (number input 1)
  have U := long_result input D G P V R B Y
  have Q := HonestImplementationShort.accept input D.engine D.widths G V R B Y
  have part := byBit input G.phase U Q
  have rest := iteWord input (words input A (literal input [true])) part (literal input [false])
  apply (iteWord input (words input W (literal input [])) (literal input [false]) rest).output
  intro x
  simp only [HonestImplementationDecoder.select,HonestImplementationRecorded.tail]
  split
  · rfl
  split
  · split <;> rfl
  · rfl

theorem accepts (input : Fits r u) (D : Ready r u S T)
    (P : History r u t) (W : Computes r u w) :
    Some r u (fun x => ((S x).copyCode (T x)).decode (t x) (w x)) := by
  have half := plus input D.widths.first (number input 3)
  have all := plus input (plus input half D.widths.second) (number input 1)
  have n := natEq input (sizeOfTrace input P) all
  have hdr := HonestImplementationHeaders.parse input D.widths P
  have after : Some r u (fun x => ((S x).parseHeader (r₁ := a x) (t x)).bind fun h =>
      HonestImplementationDecoder.select (S x) (T x) (t x) h (w x)) := by
    apply bindFlag input hdr
    intro Y p g e
    have I := Poly.restrict input p
    have R := D.sub p
    have U := P.restrict p
    exact selected I R (HonestImplementationHeaders.unpack I R.widths U e) U (W.restrict p)
  apply (iteWord input n after (literal input [false])).output
  intro x
  simp only [HonestImplementationDecoder.model,CopySetup.rounds]
  split <;> simp_all only [ne_eq,not_true_eq_false,ite_false,Option.isSome_none]

theorem revealed (input : Fits r u) (W : Computes r u w) {c : ∀ x, Copy (n x)}
    (ok : ∀ x, ((S x).copyCode (T x)).decode (t x) (w x) = some (c x)) :
    Bit r u (fun x => (c x).bit) :=
  (HonestImplementationPeek.at_head input W).output (fun x =>
    congrArg (fun b => [b]) (HonestImplementationDecoder.sound (ok x)).1.symm)

end OwfCommit.HonestImplementationLocal
