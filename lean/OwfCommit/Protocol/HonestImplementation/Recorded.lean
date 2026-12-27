import OwfCommit.Protocol.HonestImplementation.Checked

/-! Recovering the first checked proof, including its acknowledgement and header branch, on the actual transcript. -/
namespace OwfCommit.HonestImplementationRecorded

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

local notation "atPair" => HonestImplementationPeek.get

section Single
variable {H : Primitives} {n a b s d : ℕ} (S : CopySetup H n) (T : TreeCode H n a b s d)
    {t : Transcript} {h : Header n S.keyWidth} {w : Word} {z : Bits (n+1) × T.First}

theorem fields (ok : S.checkedFirst T t h w = some z) :
    w.take (n+1) = List.ofFn z.1 ∧ T.firstDecode (w.drop (n+1)) = some z.2 := by
  rw [CopySetup.checkedFirst] at ok
  obtain ⟨⟨v,r⟩,hv,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨σ,hσ,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f,hf,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · obtain rfl := Option.some.inj ok
    exact ⟨(HonestImplementationPacket.split_eq hv).1.trans (CopySetup.decodeBits_word hσ),
      (congrArg T.firstDecode (HonestImplementationPacket.split_eq hv).2).trans hf⟩
  · contradiction

def tail (a : ℕ) (t : Transcript) := (t.drop a).drop 2

theorem flag_eq (e : S.parseHeader (r₁ := a) t = some h) :
    (S.recordedFirst T t).isSome =
      (h.second && (((atPair (tail a t) 0).2 == [true]) &&
        (S.checkedFirst T t h (atPair (tail a t) 0).1).isSome)) := by
  rw [CopySetup.recordedFirst,e]
  unfold tail
  cases phase : h.second with
  | false => simp [phase]
  | true =>
    generalize (t.drop a).drop 2 = l
    rcases l with _|⟨⟨v,(_|⟨(_|_),(_|⟨d,s⟩)⟩)⟩,r⟩ <;> simp [HonestImplementationPeek.get,phase]

theorem recovered (ok : S.recordedFirst T t = some z) :
    T.firstDecode ((atPair (tail a t) 0).1.drop (n+1)) = some z.2 := by
  rw [CopySetup.recordedFirst] at ok
  obtain ⟨header,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · contradiction
  · unfold tail
    generalize (t.drop a).drop 2 = l at ok ⊢
    rcases l with _|⟨⟨v,(_|⟨(_|_),(_|⟨d,s⟩)⟩)⟩,r⟩ <;> try contradiction
    exact (fields S T (t := t) (h := header) (w := v) ok).2
end Single

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}

theorem accepted (input : Fits r u) (D : Ready r u S T) (P : History r u t) :
    Some r u (fun x => (S x).recordedFirst (T x) (t x)) := by
  apply defaultCase input (HonestImplementationHeaders.parse input D.widths P) (literal input [false])
  · intro x e
    simp [CopySetup.recordedFirst,e]
  · intro Y p g hg
    have I := Poly.restrict input p
    have R := D.sub p
    have U := P.restrict p
    have G := HonestImplementationHeaders.unpack I R.widths U hg
    have L := tailPart I (tailPart I U R.widths.first) (number I 2)
    obtain ⟨W,A⟩ := HonestImplementationPeek.read I L (number I 0)
    have B := checked I R G U W
    exact (both I G.phase (both I (same I A (literal I [true])) B)).output
      (fun i => congrArg (fun b => [b]) (flag_eq _ _ (hg i)).symm)

theorem read (input : Fits r u) (D : Ready r u S T) (P : History r u t)
    {z : ∀ x, Bits (n x+1) × (T x).First}
    (ok : ∀ x, (S x).recordedFirst (T x) (t x) = some (z x)) :
    Encoded r u T (fun x => (z x).2) := by
  have L := tailPart input (tailPart input P D.widths.first) (number input 2)
  have W := (HonestImplementationPeek.read input L (number input 0)).1
  exact extract D (drop input W D.widths.root) (fun x => recovered _ _ (ok x))

end OwfCommit.HonestImplementationRecorded
