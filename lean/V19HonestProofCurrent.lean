import V19HonestProofBlocks

/-! Uniform dispatch to an in-range copy with a blank result after the last copy, or to the public fallback at small parameters. -/
namespace OwfCommit.V19HonestProofCurrent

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
open SharedCommitment (Copies)
open V19HonestProofShares (Sound localRead shareAt consistent batch decision)
open V19HonestProofSetup (Ready)
open V19HonestProofPrograms (Calendar)
open V19HonestProofSlots (slot position start)
open V19HonestProofShort (bit_eq)

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a c : X → ℕ} {u v w : X → Word}

theorem select (input : Fits r u) (A : Computes r u (digits a)) (C : Computes r u (digits c))
    {g : ∀ x, Fin (c x) → Word}
    (D : ∀ {Y : Type} (p : Y → X) (i : ∀ y, Fin (c (p y))),
      Computes (fun y => r (p y)) (fun y => u (p y)) (digits fun y => (i y).val) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => g (p y) (i y))) :
    Computes r u (fun x => if h : a x < c x then g x ⟨a x,h⟩ else []) := by
  apply branch input (natLt input A C)
  · let p := Subtype.val (p := fun x => a x < c x)
    let i := fun y : {x // a x < c x} => (⟨a (p y),y.property⟩ : Fin (c (p y)))
    exact (D p i (A.restrict p)).output (fun y => by dsimp only; rw [dite_eq_left y.property])
  · let p := Subtype.val (p := fun x => ¬ a x < c x)
    exact (literal (Poly.restrict input p) []).output (fun y => by dsimp only; rw [dite_eq_right y.property])

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)

theorem mode (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u v)
    (regular : ∀ {Y : Type} (p : Y → X), (∀ y, V19Parameters.output (n (p y)) 0 < n (p y)) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => w (p y))) :
    Computes r u (fun x => if (V19Grid.schedule K f).copies.normal (n x) then w x else v x) := by
  have H : Checks r u (fun x => (V19Grid.schedule K f).copies.normal (n x) = true) :=
    transfer (V19HonestProofPrimitives.gate input N) (fun _ => (V19Grid.normal_iff K f _).symm)
  apply branch input H
  · let p := Subtype.val (p := fun x => (V19Grid.schedule K f).copies.normal (n x) = true)
    exact (regular p (fun i => (V19Grid.normal_iff K f _).mp i.property)).output
      (fun i => (ite_eq_left i.property).symm)
  · let p := Subtype.val (p := fun x => ¬ (V19Grid.schedule K f).copies.normal (n x) = true)
    exact (V.restrict p).output (fun i => (ite_eq_right i.property).symm)

end OwfCommit.V19HonestProofCurrent
