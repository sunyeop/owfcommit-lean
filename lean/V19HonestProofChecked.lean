import V19HonestProofPacket

/-! The public first-opening gate, including the chronological transcript, share mask and digest. -/
namespace OwfCommit.V19HonestProofChecked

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
open V19HonestProofSetup (Ready)
open V19HonestProofCodec (first_restore second_restore)
open V19HonestProofGate (Encoded rootBits decodeFirst extract wireFirst decodeSecond afterSecond)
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
  have wire := V19RoutineProofHistory.equal input (wireFirst input D V) (headPart input P D.widths.first)
  have R := V19HonestProofPublic.first input D.engine V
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
  apply bindFlag input (V19HonestProofPacket.split input D.widths.root W)
  intro B p z hz
  have R := D.sub p
  have I := Poly.restrict input p
  have V := (take I (W.restrict p) R.widths.root).output (fun i => (V19HonestProofPacket.split_eq (hz i)).1)
  have F := (drop I (W.restrict p) R.widths.root).output (fun i => (V19HonestProofPacket.split_eq (hz i)).2)
  dsimp only
  apply bindFlag I (V19HonestProofPeek.test I R.widths.root V)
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
  have K := checks input' D' (V19HonestProofHeaders.restrict G a) (P.restrict a)
    W' (Z.restrict j) V'
  apply K.output
  intro i
  simp only [condition,a]
  split
  · rename_i e
    exact congrArg (fun b => [b]) e
  · rename_i e
    exact congrArg (fun b => [b]) (Bool.eq_false_iff.mpr e)

end OwfCommit.V19HonestProofChecked
