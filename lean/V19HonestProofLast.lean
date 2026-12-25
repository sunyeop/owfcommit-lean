import V19HonestProofShort

/-! Compile the final tree test and the last mask exchange on the checked second branch. -/
namespace OwfCommit.V19HonestProofLast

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
    {σ : ∀ x, Bits (n x+1)} {f : ∀ x, (T x).First} {mask ack : X → Word} {z : X → Tree}

theorem segment (input : Fits r u) (D : Widths r u S a b) (L : History r u t) :
    History r u (fun x => secondPart (r₁ := a x) (r₂ := b x) (t x)) :=
  headPart input (tailPart input L (plus input D.first (number input 3))) D.second

theorem test (input : Fits r u) (D : Ready r u S T)
    (P : History r u t) (B : Bit r u bit) (W : Computes r u w)
    (V : Encoded r u T f) (M : Computes r u mask)
    (ok : ∀ x, (T x).secondDecode (f x) (w x) = some (z x))
    {idx : ∀ x, Bits (n x+1)} (J : Computes r u (fun x => List.ofFn (idx x))) :
    Bit r u (fun x => lastTest (T x) (t x) (bit x) (w x) (f x) (mask x) (z x) (idx x)) := by
  obtain ⟨F,R,C⟩ := D.cert
  obtain ⟨I,_,U,Q⟩ := afterSecond input D V W ok
  have A := V19RoutineProofHistory.equal input U (segment input D.widths P)
  have G := same input I (rootBits input D V)
  have K := same input (V19HonestProofPacket.mask input J B) M
  apply (both input (both input (both input A G) K) Q).output
  intro x
  obtain ⟨p,e⟩ := second_restore (C x) (ok x)
  have G1 : (T x).secondEncode (z x) = w x := ((C x).second _).trans e.symm
  have G2 : (T x).firstEncode ((T x).firstFromTree (z x)) = (T x).firstEncode (f x) := by
    rw [(C x).first,(C x).first,(T x).firstProjection,p]
  exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by
    simp only [lastTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,G1,G2,true_and]))

theorem last (input : Fits r u) (D : Ready r u S T)
    (P : History r u t) (B : Bit r u bit) (W : Computes r u w)
    (V : Encoded r u T f) (M : Computes r u mask) (A : Computes r u ack) :
    Some r u (fun x => V19HonestProofDecoder.last (S x) (T x) (t x) (h x)
      (bit x) (w x) (σ x) (f x) (mask x) (ack x)) := by
  apply andThen input (same input A (literal input [])) (literal input [false])
  · intro x e
    have ne : ack x ≠ [] := fun he => by simp [he] at e
    simp [V19HonestProofDecoder.last,ne]
  · intro Y p yes
    have I := Poly.restrict input p
    have R := D.sub p
    have eq := fun i => beq_iff_eq.mp (yes i)
    simp only [V19HonestProofDecoder.last,eq,ne_eq,not_true_eq_false,ite_false]
    apply bindFlag I (V19HonestProofPeek.test I R.widths.root (M.restrict p))
    intro U q y hy
    let j := fun x => p (q x)
    have J := Poly.restrict input j
    have V' : Encoded (fun x => r (j x)) (fun x => u (j x))
        (fun x => T (j x)) (fun x => f (j x)) := V.restrict j
    apply bindFlag J (decodeSecond J (D.sub j) V' (W.restrict j))
    intro L i tree ht
    let k := fun x => j (i x)
    have K := Poly.restrict input k
    have Z := (afterSecond (z := tree) (f := fun x => f (k x)) K (D.sub k)
      (V.restrict k) (W.restrict k) ht).2.1
    apply bindFlag K (V19HonestProofPeek.test K (D.sub k).widths.root Z)
    intro Y' g idx hidx
    let m := fun x => k (g x)
    have Idx := (Z.restrict g).output (fun x => CopySetup.decodeBits_word (hidx x))
    have verified := test (f := fun x => f (m x)) (z := fun x => tree (g x))
      (Poly.restrict input m) (D.sub m) (P.restrict m) (B.restrict m) (W.restrict m)
      (V.restrict m) (M.restrict m) (fun x => ht (g x)) Idx
    exact V19HonestProofShort.test_result verified

end OwfCommit.V19HonestProofLast
