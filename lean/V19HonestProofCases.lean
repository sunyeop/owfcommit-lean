import V19RoutineProofHistory

/-! Branching on successful parses, with separate domains for the two continuations. -/
namespace OwfCommit.V19HonestProofCases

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u v w : X → Word} {b : X → Bool} {A : X → Type}
    {o : ∀ x, Option (A x)}

abbrev Bit (r : X → ℕ) (u : X → Word) (b : X → Bool) := Computes r u (fun x => [b x])
abbrev Some (r : X → ℕ) (u : X → Word) (o : ∀ x, Option (A x)) :=
  Bit r u (fun x => (o x).isSome)

theorem flag (C : Bit r u b) : Checks r u (fun x => b x = true) :=
  C.output (by intro x; simp)

theorem casesOf (input : Fits r u) (C : Some r u o)
    (Y : ∀ {Y : Type} (p : Y → X) (a : ∀ y, A (p y)), (∀ y, o (p y) = some (a y)) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => v (p y)))
    (N : ∀ {Y : Type} (p : Y → X), (∀ y, o (p y) = none) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => v (p y))) :
    Computes r u v := by
  apply branch input (flag C)
  · let p := Subtype.val (p := fun x => (o x).isSome = true)
    exact Y p (fun i => (o i.val).get i.property) (fun _ => (Option.some_get _).symm)
  · let p := Subtype.val (p := fun x => ¬ (o x).isSome = true)
    exact N p (fun i => Option.not_isSome_iff_eq_none.mp i.property)

theorem defaultCase (input : Fits r u) (C : Some r u o) (D : Computes r u w)
    (N : ∀ x, o x = none → v x = w x)
    (Y : ∀ {Y : Type} (p : Y → X) (a : ∀ y, A (p y)), (∀ y, o (p y) = some (a y)) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => v (p y))) :
    Computes r u v := by
  apply casesOf input C Y
  intro U p h
  exact (D.restrict p).output (fun i => (N _ (h i)).symm)

theorem bindFlag {B : X → Type} {g : ∀ x, A x → Option (B x)} (input : Fits r u) (C : Some r u o)
    (Y : ∀ {Y : Type} (p : Y → X) (a : ∀ y, A (p y)), (∀ y, o (p y) = some (a y)) →
      Some (fun y => r (p y)) (fun y => u (p y)) (fun y => g (p y) (a y))) :
    Some r u (fun x => (o x).bind (g x)) := by
  apply defaultCase input C (literal input [false])
  · intro x e
    simp [e]
  · intro U p a h
    apply (Y p a h).output
    intro i
    simp [h i]

theorem byTest (input : Fits r u) (B : Bit r u b)
    (Y : ∀ {Y : Type} (p : Y → X), (∀ y, b (p y) = true) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => v (p y)))
    (N : ∀ {Y : Type} (p : Y → X), (∀ y, b (p y) = false) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => v (p y))) :
    Computes r u v := by
  apply branch input (flag B)
  · exact Y (Subtype.val (p := fun x => b x = true)) (fun i => i.property)
  · exact N (Subtype.val (p := fun x => ¬ b x = true)) (fun i => Bool.eq_false_iff.mpr i.property)

theorem andThen (input : Fits r u) (B : Bit r u b) (D : Computes r u w)
    (N : ∀ x, b x = false → v x = w x)
    (Y : ∀ {Y : Type} (p : Y → X), (∀ y, b (p y) = true) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => v (p y))) :
    Computes r u v := by
  apply byTest input B Y
  intro U p h
  exact (D.restrict p).output (fun i => (N _ (h i)).symm)

theorem yes (input : Fits r u) : Bit r u (fun _ => true) := literal input [true]
theorem no (input : Fits r u) : Bit r u (fun _ => false) := literal input [false]

end OwfCommit.V19HonestProofCases
