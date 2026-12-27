import OwfCommit.Machines.WordAlgorithms.Find
import OwfCommit.Protocol.HonestImplementation.Rules

/-! Exact option-valued traversal and concatenation in input order, including the empty list and any missing element. -/
namespace OwfCommit.WordAlgorithmMapM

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
open WordAlgorithmFind (tag Found present recover search)
open HonestImplementationNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open HonestImplementationSpec (Spec)
open HonestImplementationRules (challenges)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α β : Type}

def values (f : α → Option β) (e : β → Word) (l : List α) :=
  l.flatMap fun a => ((f a).map e).getD []

theorem valid_eq (f : α → Option β) (l : List α) :
    (l.mapM f).isSome = l.all (fun a => (f a).isSome) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons,List.all_cons,← ih]
    cases f a <;> cases l.mapM f <;> rfl

theorem values_eq (f : α → Option β) (e : β → Word) (l : List α) {t : List β}
    (ok : l.mapM f = some t) : values f e l = t.flatMap e := by
  induction l generalizing t with
  | nil =>
    cases ok
    rfl
  | cons a l ih =>
    rw [List.mapM_cons] at ok
    cases ha : f a with
    | none => simp [ha] at ok
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha,hl] at ok
      | some t' =>
        simp only [ha,hl] at ok
        change some (b :: t') = some t at ok
        obtain rfl := Option.some.inj ok
        rw [values,List.flatMap_cons,ha,List.flatMap_cons]
        exact congrArg (e b ++ ·) (ih hl)

theorem tag_eq (f : α → Option β) (e : β → Word) (l : List α) :
    tag id ((l.mapM f).map (fun t => t.flatMap e)) =
      if l.all (fun a => (f a).isSome) then true :: values f e l else [] := by
  rw [← valid_eq]
  cases h : l.mapM f with
  | none => rfl
  | some t =>
    rw [values_eq f e l h]
    rfl

theorem tag_drop (e : β → Word) (o : Option β) :
    (tag e o).drop 1 = (o.map e).getD [] := by cases o <;> rfl

variable {X : Type} {r : X → ℕ} {u : X → Word} {e : X → α → Word} {v : X → β → Word}
    {l : X → List α} {f : X → α → Option β}

theorem build (input : Fits r u) (L : Data r u e l)
    (D : ∀ {Y : Type} (p : Y → X) {w : Y → Word} {a : Y → α},
      Fits (fun y => r (p y)) w → Computes (fun y => r (p y)) w (fun y => u (p y)) →
      Computes (fun y => r (p y)) w (fun y => e (p y) (a y)) →
      Found (fun y => r (p y)) w (fun y => v (p y)) (fun y => f (p y) (a y))) :
    Found r u (fun _ => id) (fun x => ((l x).mapM (f x)).map fun t => t.flatMap (v x)) := by
  have K : Bit r u (fun x => (l x).all (fun a => (f x a).isSome)) := by
    apply WordAlgorithmFind.all (f := fun x a => (f x a).isSome) input L
    intro Y p w a h U A
    exact present h (D p (a := a) h U A)
  have M : Computes r u (fun x => values (f x) (v x) (l x)) := by
    apply collect (g := fun x a => ((f x a).map (v x)).getD []) input L
    intro Y p w i h U _ A
    have F := D p (a := fun y => (l (p y)).get (i y)) h U A
    exact (drop h F (number h 1)).output (fun _ => tag_drop ..)
  apply (byBit input K (cat input (literal input [true]) M) (literal input [])).output
  intro x
  exact (tag_eq ..).symm

theorem map {o : X → Option α} {g : X → α → β} (input : Fits r u)
    (F : Found r u e o)
    (D : ∀ {Y : Type} (p : Y → X) (a : Y → α),
      (∀ y, o (p y) = some (a y)) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => e (p y) (a y)) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => v (p y) (g (p y) (a y)))) :
    Found r u v (fun x => (o x).map (g x)) := by
  apply defaultCase input (present input F) (literal input [])
  · intro x h
    simp [h,tag]
  · intro Y p a e
    have h := Poly.restrict input p
    have E := D p a e (recover h (F.restrict p) e)
    exact (cat h (literal h [true]) E).output (fun i => by simp [e i,tag])

end OwfCommit.WordAlgorithmMapM
