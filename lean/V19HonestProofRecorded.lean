import V19HonestProofChecked

/-! Recovering the first checked proof, including its acknowledgement and header branch, on the actual transcript. -/
namespace OwfCommit.V19HonestProofRecorded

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
open V19HonestProofChecked (checked)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

local notation "atPair" => V19HonestProofPeek.get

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
    exact ⟨(V19HonestProofPacket.split_eq hv).1.trans (CopySetup.decodeBits_word hσ),
      (congrArg T.firstDecode (V19HonestProofPacket.split_eq hv).2).trans hf⟩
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
    rcases l with _|⟨⟨v,(_|⟨(_|_),(_|⟨d,s⟩)⟩)⟩,r⟩ <;> simp [V19HonestProofPeek.get,phase]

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
  apply defaultCase input (V19HonestProofHeaders.parse input D.widths P) (literal input [false])
  · intro x e
    simp [CopySetup.recordedFirst,e]
  · intro Y p g hg
    have I := Poly.restrict input p
    have R := D.sub p
    have U := P.restrict p
    have G := V19HonestProofHeaders.unpack I R.widths U hg
    have L := tailPart I (tailPart I U R.widths.first) (number I 2)
    obtain ⟨W,A⟩ := V19HonestProofPeek.read I L (number I 0)
    have B := checked I R G U W
    exact (both I G.phase (both I (same I A (literal I [true])) B)).output
      (fun i => congrArg (fun b => [b]) (flag_eq _ _ (hg i)).symm)

theorem read (input : Fits r u) (D : Ready r u S T) (P : History r u t)
    {z : ∀ x, Bits (n x+1) × (T x).First}
    (ok : ∀ x, (S x).recordedFirst (T x) (t x) = some (z x)) :
    Encoded r u T (fun x => (z x).2) := by
  have L := tailPart input (tailPart input P D.widths.first) (number input 2)
  have W := (V19HonestProofPeek.read input L (number input 0)).1
  exact extract D (drop input W D.widths.root) (fun x => recovered _ _ (ok x))

end OwfCommit.V19HonestProofRecorded
