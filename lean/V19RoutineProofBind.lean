import V19RoutineProofMapM

/-! Composition with short-circuiting for optional data. -/
namespace OwfCommit.V19RoutineProofBind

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
open V19RoutineProofFind (tag Found present recover search)
open V19HonestProofNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open V19HonestProofSpec (Spec)
open V19HonestProofRules (challenges)

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α β X : Type} {r : X → ℕ} {u : X → Word} {e : X → α → Word}
    {v : X → β → Word} {o : X → Option α} {g : X → α → Option β}

theorem bind (input : Fits r u) (F : Found r u e o)
    (D : ∀ {Y : Type} (p : Y → X) (a : Y → α),
      (∀ y, o (p y) = some (a y)) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => e (p y) (a y)) →
      Found (fun y => r (p y)) (fun y => u (p y)) (fun y => v (p y)) (fun y => g (p y) (a y))) :
    Found r u v (fun x => (o x).bind (g x)) := by
  apply defaultCase input (present input F) (literal input [])
  · intro x h
    simp [h,tag]
  · intro Y p a e
    have h := Poly.restrict input p
    have E := D p a e (recover h (F.restrict p) e)
    exact E.output (fun y => by simp [e y])

theorem value (input : Fits r u) (F : Found r u e o) :
    Computes r u (fun x => ((o x).map (e x)).getD []) :=
  (drop input F (number input 1)).output (fun _ => V19RoutineProofMapM.tag_drop ..)

end OwfCommit.V19RoutineProofBind
