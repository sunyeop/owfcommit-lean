import V19HonestProofChecked
import V19Abort

/-! The extra first disclosure check is invoked exactly at the boundary specified by the public grammar. -/
namespace OwfCommit.V19HonestProofOpeningGate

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
open V19Abort (openingGate)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}

theorem next_eq (p : Transcript) (j : ℕ) :
    (p[j]?).map Prod.snd = some [true] ↔
      (V19HonestProofPeek.get p j).2 = [true] := by
  unfold V19HonestProofPeek.get
  rw [List.headD_eq_head?_getD,List.head?_drop]
  cases p[j]? <;> simp

theorem phase (input : Fits r u) (P : History r u t) (A : Computes r u (digits a)) :
    Checks r u (fun x => ((t x)[a x]?).map Prod.snd = some [true]) := by
  have L := (V19HonestProofPeek.read input P A).2
  exact transfer (V19RoutineProofEqual.words input L (literal input [true]))
    (fun _ => (next_eq ..).symm)

theorem request (input : Fits r u) (D : Ready r u S T) (P : History r u t)
    (W : Computes r u w) :
    Some r u (fun x => ((S x).parseHeader (r₁ := a x) (t x)).bind fun g =>
      (S x).checkedFirst (T x) (t x) g (w x)) := by
  apply bindFlag input (V19HonestProofHeaders.parse input D.widths P)
  intro Y p g hg
  have I := Poly.restrict input p
  have L := P.restrict p
  have R := D.sub p
  have G := V19HonestProofHeaders.unpack I R.widths L hg
  exact V19HonestProofChecked.checked I R G L (W.restrict p)

theorem gate (input : Fits r u) (D : Ready r u S T) (P : History r u t)
    (W : Computes r u w) :
    Bit r u (fun x => openingGate (T x) (S x) (t x) (w x)) := by
  have A := D.widths.first
  have K := natEq input (sizeOfTrace input P) (plus input A (number input 2))
  have F := phase input P (plus input A (number input 1))
  have R := V19RoutineProofPredicate.and input K F
  apply (iteWord input R (request input D P W) (yes input)).output
  intro x
  dsimp only [openingGate]
  split <;> simp_all only

end OwfCommit.V19HonestProofOpeningGate
