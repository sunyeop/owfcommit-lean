import OwfCommit.Protocol.HonestImplementation.Decoder

/-! The branch-one acceptance test, including the mandatory empty exchanges in the padding period. -/
namespace OwfCommit.HonestImplementationShort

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

theorem empties (input : Fits r u) (L : History r u l) :
    Bit r u (fun x => (l x).all (fun p => p.1.isEmpty && p.2.isEmpty)) := by
  have N := sizeOfTrace input L
  have h := room input N
  have A := (WordAlgorithmPair.tail h).seq (L.restrict
    (fun i : Range (fun x => (l x).length) => i.1))
  obtain ⟨F,G⟩ := WordAlgorithmHistory.read (i := fun i => i.2) h A
    (GateArithmeticTable.index input N)
  let test := fun p : Message × Message => p.1.isEmpty && p.2.isEmpty
  have J := every input N (b := fun x i => test ((l x).get i))
    (both h (HonestImplementationPeek.if_empty h F) (HonestImplementationPeek.if_empty h G))
  have e (d : Transcript) : (List.ofFn (fun i => test (d.get i))).all id = d.all test := by
    change (List.ofFn (test ∘ d.get)).all id = _
    rw [← List.map_ofFn,List.ofFn_get,List.all_map]
    rfl
  exact J.output fun _ => congrArg (fun b => [b]) (e _)

theorem bit_eq (input : Fits r u) {c : X → Bool} (B : Bit r u bit) (C : Bit r u c) :
    Bit r u (fun x => bit x == c x) := by
  apply (neg input (WordAlgorithmBit.xor input B C)).output
  intro x
  dsimp only
  cases bit x <;> cases c x <;> rfl

theorem test_result {A : X → Type} {c : ∀ x, A x} (B : Bit r u bit) :
    Some r u (fun x => if bit x then some (c x) else none) := by
  apply B.output
  intro x
  dsimp only
  cases bit x <;> rfl

theorem accept (input : Fits r u) (E : Engine r u H) (D : Widths r u S a b)
    (G : Fields r u h) (V : Computes r u word) (L : History r u l)
    (B : Bit r u bit) (W : Computes r u w) :
    Some r u (fun x => short (S x) (h x) (word x) (l x) (bit x) (w x)) := by
  apply andThen input (empties input L) (literal input [false])
  · intro x e
    simp [short,e]
  · intro Y p clear
    have I := Poly.restrict input p
    have D' := HonestImplementationHeaders.sub D p
    have V' := V.restrict p
    have m := masked I D' V'
    simp only [short,clear,Bool.not_true,Bool.false_eq_true,ite_false]
    apply bindFlag I m
    intro U q z hz
    have J := Poly.restrict I q
    have R := HonestImplementationHeaders.sub D' q
    have seed := (take J (V'.restrict q) R.seed).output
      (fun i => (masked_data _ (hz i)).1)
    have mask := (drop J (V'.restrict q) R.seed).output
      (fun i => (masked_data _ (hz i)).2)
    let p' := fun i => p (q i)
    have tail := W.restrict p'
    apply bindFlag J (HonestImplementationPeek.test J R.root tail)
    intro Z j y hy
    have K := Poly.restrict J j
    let a := fun i => p' (j i)
    have O := E a K (identity _ _)
    have σ := (tail.restrict j).output (fun i => CopySetup.decodeBits_word (hy i))
    have dg := same K (O.target (G.key.restrict a) σ) (G.hash.restrict a)
    have ib := O.bit (seed.restrict j) σ
    have mb := bit_eq K (WordAlgorithmBit.xor K (B.restrict a) ib) (mask.restrict j)
    exact test_result (both K dg mb)

end OwfCommit.HonestImplementationShort
