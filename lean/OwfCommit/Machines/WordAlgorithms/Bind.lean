import OwfCommit.Machines.WordAlgorithms.MapM

/-! Composition with short-circuiting for optional data. -/
namespace OwfCommit.WordAlgorithmBind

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
  (drop input F (number input 1)).output (fun _ => WordAlgorithmMapM.tag_drop ..)

end OwfCommit.WordAlgorithmBind
