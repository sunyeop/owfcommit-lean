import V19HonestProofDecoder

/-! The branch-one acceptance test, including the mandatory empty exchanges in the padding period. -/
namespace OwfCommit.V19HonestProofShort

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
open V19HonestProofRecorded (tail)
open private OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked
  OwfCommit.TwoPhaseCommitment.CopySetup.decode from TwoPhaseCommitment
open V19HonestProofDecoder (short long lastTest)
open V19HonestProofPacket (masked masked_data)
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
  have A := (V19RoutineProofPair.tail h).seq (L.restrict
    (fun i : Range (fun x => (l x).length) => i.1))
  obtain ⟨F,G⟩ := V19RoutineProofHistory.read (i := fun i => i.2) h A
    (V19CircuitProofTable.index input N)
  let test := fun p : Message × Message => p.1.isEmpty && p.2.isEmpty
  have J := every input N (b := fun x i => test ((l x).get i))
    (both h (V19HonestProofPeek.if_empty h F) (V19HonestProofPeek.if_empty h G))
  have e (d : Transcript) : (List.ofFn (fun i => test (d.get i))).all id = d.all test := by
    change (List.ofFn (test ∘ d.get)).all id = _
    rw [← List.map_ofFn,List.ofFn_get,List.all_map]
    rfl
  exact J.output fun _ => congrArg (fun b => [b]) (e _)

theorem bit_eq (input : Fits r u) {c : X → Bool} (B : Bit r u bit) (C : Bit r u c) :
    Bit r u (fun x => bit x == c x) := by
  apply (neg input (V19RoutineProofBit.xor input B C)).output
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
    have D' := V19HonestProofHeaders.sub D p
    have V' := V.restrict p
    have m := masked I D' V'
    simp only [short,clear,Bool.not_true,Bool.false_eq_true,ite_false]
    apply bindFlag I m
    intro U q z hz
    have J := Poly.restrict I q
    have R := V19HonestProofHeaders.sub D' q
    have seed := (take J (V'.restrict q) R.seed).output
      (fun i => (masked_data _ (hz i)).1)
    have mask := (drop J (V'.restrict q) R.seed).output
      (fun i => (masked_data _ (hz i)).2)
    let p' := fun i => p (q i)
    have tail := W.restrict p'
    apply bindFlag J (V19HonestProofPeek.test J R.root tail)
    intro Z j y hy
    have K := Poly.restrict J j
    let a := fun i => p' (j i)
    have O := E a K (identity _ _)
    have σ := (tail.restrict j).output (fun i => CopySetup.decodeBits_word (hy i))
    have dg := same K (O.target (G.key.restrict a) σ) (G.hash.restrict a)
    have ib := O.bit (seed.restrict j) σ
    have mb := bit_eq K (V19RoutineProofBit.xor K (B.restrict a) ib) (mask.restrict j)
    exact test_result (both K dg mb)

end OwfCommit.V19HonestProofShort
