import V19RoutineProofList

/-! A first-match search on framed lists. Prefix each matching payload with a marker so a successful empty result is distinct from a miss. -/
namespace OwfCommit.V19RoutineProofFind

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
open V19RoutineProofSequence (Data serial chunk total)
open V19RoutineProofGather (gather)
open V19HonestProofCases (Bit Some byTest casesOf defaultCase flag yes no)
open V19RoutineProofList (collect prefixPart concatenate)
open V19RoutineProofScan (project)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α : Type}

def tag (e : α → Word) (a : Option α) : Word :=
  match a with
  | none => []
  | some z => true :: e z

theorem tag_bit (e : α → Word) (a : Option α) :
    V19HonestProofPeek.single (tag e a) = a.isSome := by cases a <;> rfl

theorem search_eq (e : α → Word) (f : α → Bool) (l : List α) :
    value (l.flatMap fun a => if f a then frame (true :: e a) else []) = tag e (l.find? f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h,ih,tag] at *

variable {X : Type} {r : X → ℕ} {u : X → Word} {e : X → α → Word}
    {l : X → List α} {o : X → Option α} {a : X → α} {f : X → α → Bool}

abbrev Found (r : X → ℕ) (u : X → Word) (e : X → α → Word) (o : X → Option α) :=
  Computes r u (fun x => tag (e x) (o x))

theorem present (input : Fits r u) (L : Found r u e o) : Some r u o :=
  (V19HonestProofPeek.at_head input L).output (fun _ => congrArg (fun z => [z]) (tag_bit ..))

theorem recover (input : Fits r u) (L : Found r u e o) (eq : ∀ x, o x = some (a x)) :
    Computes r u (fun x => e x (a x)) := by
  apply (drop input L (number input 1)).output
  intro x
  rw [eq]
  rfl

theorem search (input : Fits r u) (L : Data r u e l)
    (D : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {z : Y → α},
      Fits (fun y => r (p y)) v → Computes (fun y => r (p y)) v (fun y => u (p y)) →
      Computes (fun y => r (p y)) v (fun y => e (p y) (z y)) →
      Bit (fun y => r (p y)) v (fun y => f (p y) (z y))) :
    Found r u e (fun x => (l x).find? (f x)) := by
  let g := fun x z => if f x z then frame (true :: e x z) else []
  have A : Computes r u (fun x => (l x).flatMap (g x)) := by
    apply collect (g := g) input L
    intro Y p v i h U _ E
    have B := D p (z := fun y => (l (p y)).get (i y)) h U E
    exact byBit h B (wrap h (cat h (literal h [true]) E)) (literal h [])
  exact (V19RoutineProofScan.read input A).1.output (fun _ => search_eq ..)

theorem all (input : Fits r u) (L : Data r u e l)
    (D : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {z : Y → α},
      Fits (fun y => r (p y)) v → Computes (fun y => r (p y)) v (fun y => u (p y)) →
      Computes (fun y => r (p y)) v (fun y => e (p y) (z y)) →
      Bit (fun y => r (p y)) v (fun y => f (p y) (z y))) :
    Bit r u (fun x => (l x).all (f x)) := by
  have A : Computes r u (fun x => (l x).map (f x)) := by
    have K : Computes r u (fun x => (l x).flatMap (fun z => [f x z])) := by
      apply collect (g := fun x z => [f x z]) input L
      intro Y p v i h U _ E
      exact D p (z := fun y => (l (p y)).get (i y)) h U E
    apply K.output
    intro x
    induction l x with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons,List.map_cons,ih]; rfl
  apply (V19RoutineProofEqual.words input A (uniformBits input (len input A) true)).output
  intro x
  exact congrArg (fun z => [z]) ((V19RoutineProofGather.flag_eq _).trans (by simp))

end OwfCommit.V19RoutineProofFind
