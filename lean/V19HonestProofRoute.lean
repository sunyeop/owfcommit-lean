import V19HonestProofResponse

/-! Reusable dispatch at the three public stages separating the two phases. Optional outputs use an explicit default. -/
namespace OwfCommit.V19HonestProofRoute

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
open V19HonestProofRules (size_flag)
open V19HonestProofTraverse (Traversal)
open V19HonestProofReplies (response)
open NativeTape (Reader)
open V19HonestProofResponse (Source)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def route (m a : ℕ) (x y z v w : Word) : Word :=
  if m < a then x else
  if m-a = 0 then y else
  if m-a = 1 then z else
  if m-a = 2 then v else w

variable {X : Type} {r m a : X → ℕ} {u v w x y z : X → Word}
    {A : X → Type} {o : ∀ i, Option (A i)} {g : ∀ i, A i → Word}

theorem dispatch (input : Fits r u) (M : Computes r u (digits m)) (L : Computes r u (digits a))
    (F : Computes r u x) (G : Computes r u y) (H : Computes r u z)
    (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun i => route (m i) (a i) (x i) (y i) (z i) (v i) (w i)) := by
  have J := minus input M L
  exact iteWord input (natLt input M L) F (iteWord input (natEq input J (number input 0)) G
    (iteWord input (natEq input J (number input 1)) H
      (iteWord input (natEq input J (number input 2)) V W)))

theorem optional (input : Fits r u) (C : Some r u o)
    (Y : ∀ {Y : Type} (p : Y → X) (a : ∀ y, A (p y)), (∀ y, o (p y) = some (a y)) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => g (p y) (a y))) :
    Computes r u (fun i => ((o i).map (g i)).getD []) := by
  apply defaultCase input C (literal input [])
  · intro i e
    simp [e]
  · intro B p a e
    exact (Y p a e).output (fun i => by simp [e i])

variable {n b s d : X → ℕ} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}

theorem secondPartData (input : Fits r u) (D : Widths r u S a b) (P : History r u t) :
    History r u (fun i => secondPart (r₁ := a i) (r₂ := b i) (t i)) :=
  headPart input (tailPart input P (plus input D.first (number input 3))) D.second

theorem offset (input : Fits r u) (D : Widths r u S a b) (P : History r u t) :
    Computes r u (digits fun i => (t i).length - a i - 3) :=
  minus input (minus input (sizeOfTrace input P) D.first) (number input 3)

end

end OwfCommit.V19HonestProofRoute
