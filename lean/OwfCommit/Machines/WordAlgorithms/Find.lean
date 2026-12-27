import OwfCommit.Machines.WordAlgorithms.List

/-! A first-match search on framed lists. Prefix each matching payload with a marker so a successful empty result is distinct from a miss. -/
namespace OwfCommit.WordAlgorithmFind

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open WordAlgorithmSequence (Data serial chunk total)
open WordAlgorithmGather (gather)
open HonestImplementationCases (Bit Some byTest casesOf defaultCase flag yes no)
open WordAlgorithmList (collect prefixPart concatenate)
open WordAlgorithmScan (project)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α : Type}

def tag (e : α → Word) (a : Option α) : Word :=
  match a with
  | none => []
  | some z => true :: e z

theorem tag_bit (e : α → Word) (a : Option α) :
    HonestImplementationPeek.single (tag e a) = a.isSome := by cases a <;> rfl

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
  (HonestImplementationPeek.at_head input L).output (fun _ => congrArg (fun z => [z]) (tag_bit ..))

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
  exact (WordAlgorithmScan.read input A).1.output (fun _ => search_eq ..)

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
  apply (WordAlgorithmEqual.words input A (uniformBits input (len input A) true)).output
  intro x
  exact congrArg (fun z => [z]) ((WordAlgorithmGather.flag_eq _).trans (by simp))

end OwfCommit.WordAlgorithmFind
