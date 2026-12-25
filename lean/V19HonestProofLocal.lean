import V19HonestProofLast

/-! Polynomial-time acceptance of both branches of a single copy. The choice, acknowledgement, and total round count are all checked. -/
namespace OwfCommit.V19HonestProofLocal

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
    (fun i => (V19HonestProofRecorded.fields _ _ (hz i)).2)
  dsimp only
  apply bindFlag I (get? I (L.restrict p) R.widths.second)
  intro U q pair hp
  let j := fun i => p (q i)
  have J := Poly.restrict input j
  have A := D.sub j
  obtain ⟨M,K⟩ := V19HonestProofPeek.read J (L.restrict j) A.widths.second
  have eq := fun i => V19HonestProofPeek.get_of_some (hp i)
  exact V19HonestProofLast.last (h := fun i => h (j i)) (σ := fun i => (z (q i)).1)
    (f := fun i => (z (q i)).2) J A (P.restrict j) (B.restrict j) (W.restrict j) (Z.restrict q)
    (M.output (fun i => congrArg Prod.fst (eq i))) (K.output (fun i => congrArg Prod.snd (eq i)))

theorem selected (input : Fits r u) (D : Ready r u S T) (G : Fields r u h)
    (P : History r u t) (W : Computes r u w) :
    Some r u (fun x => V19HonestProofDecoder.select (S x) (T x) (t x) (h x) (w x)) := by
  have L := tailPart input (tailPart input P D.widths.first) (number input 2)
  obtain ⟨V,A⟩ := V19HonestProofPeek.read input L (number input 0)
  have R := tailPart input L (number input 1)
  have B := V19HonestProofPeek.at_head input W
  have Y := drop input W (number input 1)
  have U := long_result input D G P V R B Y
  have Q := V19HonestProofShort.accept input D.engine D.widths G V R B Y
  have part := byBit input G.phase U Q
  have rest := iteWord input (words input A (literal input [true])) part (literal input [false])
  apply (iteWord input (words input W (literal input [])) (literal input [false]) rest).output
  intro x
  simp only [V19HonestProofDecoder.select,V19HonestProofRecorded.tail]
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
  have hdr := V19HonestProofHeaders.parse input D.widths P
  have after : Some r u (fun x => ((S x).parseHeader (r₁ := a x) (t x)).bind fun h =>
      V19HonestProofDecoder.select (S x) (T x) (t x) h (w x)) := by
    apply bindFlag input hdr
    intro Y p g e
    have I := Poly.restrict input p
    have R := D.sub p
    have U := P.restrict p
    exact selected I R (V19HonestProofHeaders.unpack I R.widths U e) U (W.restrict p)
  apply (iteWord input n after (literal input [false])).output
  intro x
  simp only [V19HonestProofDecoder.model,CopySetup.rounds]
  split <;> simp_all only [ne_eq,not_true_eq_false,ite_false,Option.isSome_none]

theorem revealed (input : Fits r u) (W : Computes r u w) {c : ∀ x, Copy (n x)}
    (ok : ∀ x, ((S x).copyCode (T x)).decode (t x) (w x) = some (c x)) :
    Bit r u (fun x => (c x).bit) :=
  (V19HonestProofPeek.at_head input W).output (fun x =>
    congrArg (fun b => [b]) (V19HonestProofDecoder.sound (ok x)).1.symm)

end OwfCommit.V19HonestProofLocal
