import OwfCommit.Protocol.HonestImplementation.Packet

/-! The public first-opening gate, including the chronological transcript, share mask and digest. -/
namespace OwfCommit.HonestImplementationChecked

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def condition {H : Primitives} {n a b s d : ℕ} (S : CopySetup H n)
    (T : TreeCode H n a b s d) (h : Header n S.keyWidth)
    (t : Transcript) (w : Word) (σ : Bits (n+1)) (f : T.First) :=
  (T.firstEncode f == w) && (T.firstWire (T.firstProof f) == firstPart (r₁ := a) t) &&
    (T.firstProof f).verify H && ((T.firstProof f).index == List.ofFn (T.firstRoot f)) &&
    (List.ofFn (maskString (T.firstRoot f) σ) == List.ofFn h.mask) &&
    (H.targetHash (List.ofFn h.key) (List.ofFn σ) == h.hash)

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}
    {y : ∀ x, Bits (n x+1)} {f : ∀ x, (T x).First}

theorem checks (input : Fits r u) (D : Ready r u S T) (G : Fields r u h)
    (P : History r u t) (W : Computes r u w) (Y : Computes r u (fun x => List.ofFn (y x)))
    (V : Encoded r u T f) :
    Bit r u (fun x => condition (S x) (T x) (h x) (t x) (w x) (y x) (f x)) := by
  obtain ⟨_,_,C⟩ := D.cert
  have E : Computes r u (fun x => (T x).firstEncode (f x)) :=
    V.output (fun x => ((C x).first _).symm)
  have wire := WordAlgorithmHistory.equal input (wireFirst input D V) (headPart input P D.widths.first)
  have R := HonestImplementationPublic.first input D.engine V
  have J := rootBits input D V
  have F := same input (xorWords input J Y) G.mask
  have U := same input ((D.ops input).target G.key Y) G.hash
  have A := both input (both input (same input E W) wire) R.check
  apply (both input (both input (both input A (same input R.index J)) F) U).output
  intro x
  exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by
    simp only [condition,firstPart,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    rfl))

theorem checked (input : Fits r u) (D : Ready r u S T) (G : Fields r u h)
    (P : History r u t) (W : Computes r u w) :
    Some r u (fun x => (S x).checkedFirst (T x) (t x) (h x) (w x)) := by
  unfold CopySetup.checkedFirst
  apply bindFlag input (HonestImplementationPacket.split input D.widths.root W)
  intro B p z hz
  have R := D.sub p
  have I := Poly.restrict input p
  have V := (take I (W.restrict p) R.widths.root).output (fun i => (HonestImplementationPacket.split_eq (hz i)).1)
  have F := (drop I (W.restrict p) R.widths.root).output (fun i => (HonestImplementationPacket.split_eq (hz i)).2)
  dsimp only
  apply bindFlag I (HonestImplementationPeek.test I R.widths.root V)
  intro C q g hg
  have U := R.sub q
  have J := Poly.restrict I q
  have Z := (V.restrict q).output (fun i => CopySetup.decodeBits_word (hg i))
  have A := F.restrict q
  apply bindFlag J (decodeFirst J U A)
  intro L j f hf
  have input' := Poly.restrict J j
  have D' := U.sub j
  have W' := A.restrict j
  have V' := extract (f := f) D' W' hf
  let a := fun i => p (q (j i))
  have K := checks input' D' (HonestImplementationHeaders.restrict G a) (P.restrict a)
    W' (Z.restrict j) V'
  apply K.output
  intro i
  simp only [condition,a]
  split
  · rename_i e
    exact congrArg (fun b => [b]) e
  · rename_i e
    exact congrArg (fun b => [b]) (Bool.eq_false_iff.mpr e)

end OwfCommit.HonestImplementationChecked
