import V19RoutineProofSequence
import V19RoutineProofGather
import V19HonestProofPeek

/-! Polynomial routines for framed lists. The range passed to a flat map knows both the index and the encoded element. -/
namespace OwfCommit.V19RoutineProofList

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α : Type} {X : Type} {r j : X → ℕ} {u : X → Word}
    {e : X → α → Word} {l t : X → List α}

theorem prefix_data (e : α → Word) (l : List α) (j : ℕ) :
    (chunk e l).take ((chunk e l).length - (chunk e (l.drop j)).length) =
      chunk e (l.take j) := by
  have eq : chunk e l = chunk e (l.take j) ++ chunk e (l.drop j) := by
    rw [← V19RoutineProofSequence.chunk_append,List.take_append_drop]
  rw [eq,List.length_append,Nat.add_sub_cancel,List.take_left]

theorem prefixPart (input : Fits r u) (L : Data r u e l) (J : Computes r u (digits j)) :
    Data r u e (fun x => (l x).take (j x)) := by
  have T := V19RoutineProofSequence.tail input L J
  have W := V19RoutineProofSequence.data input L
  have R := V19RoutineProofSequence.data input T
  refine V19RoutineProofPair.mk input
    (numEq (minus input (V19RoutineProofSequence.count input L)
      (V19RoutineProofSequence.count input T)) ?_)
    ((take input W (minus input (len input W) (len input R))).output (fun _ => prefix_data ..))
  intro x
  rw [List.length_drop,List.length_take]
  omega

theorem concatenate (input : Fits r u) (L : Data r u e l) (T : Data r u e t) :
    Data r u e (fun x => l x ++ t x) :=
  V19RoutineProofPair.mk input
    (numEq (plus input (V19RoutineProofSequence.count input L)
      (V19RoutineProofSequence.count input T)) (fun _ => List.length_append.symm))
    ((cat input (V19RoutineProofSequence.data input L) (V19RoutineProofSequence.data input T)).output
      (fun _ => (V19RoutineProofSequence.chunk_append ..).symm))

theorem located (l : List α) (g : α → Word) :
    gather (fun i => g (l.get i)) = l.flatMap g := by
  change (List.ofFn (g ∘ l.get)).flatten = _
  rw [← List.map_ofFn,List.ofFn_get,List.flatMap_def]

theorem collect (input : Fits r u) (L : Data r u e l) {g : X → α → Word}
    (D : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {i : ∀ y, Fin (l (p y)).length},
      Fits (fun y => r (p y)) v → Computes (fun y => r (p y)) v (fun y => u (p y)) →
      Computes (fun y => r (p y)) v (digits fun y => (i y).val) →
      Computes (fun y => r (p y)) v (fun y => e (p y) ((l (p y)).get (i y))) →
      Computes (fun y => r (p y)) v (fun y => g (p y) ((l (p y)).get (i y)))) :
    Computes r u (fun x => (l x).flatMap (g x)) := by
  have N := V19RoutineProofSequence.count input L
  let p := fun i : Range (fun x => (l x).length) => i.1
  have h := room input N
  have V := V19RoutineProofPair.tail h
  have J := V19CircuitProofTable.index input N
  have A := V19RoutineProofSequence.get (i := fun i => i.2) h (V.seq (L.restrict p)) J
  have B := D p (i := fun i => i.2) h V J A
  exact (V19RoutineProofGather.words input N
    (w := fun x i => g x ((l x).get i)) B).output (fun _ => located ..)

theorem sum (input : Fits r u) (L : Data r u e l) {g : X → α → ℕ}
    (D : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {a : Y → α},
      Fits (fun y => r (p y)) v →
      Computes (fun y => r (p y)) v (fun y => u (p y)) →
      Computes (fun y => r (p y)) v (fun y => e (p y) (a y)) →
      Computes (fun y => r (p y)) v (digits fun y => g (p y) (a y))) :
    Computes r u (digits fun x => ((l x).map (g x)).sum) := by
  have A : Computes r u (fun x => (l x).flatMap (fun a => ones (g x a))) := by
    apply collect (g := fun x a => ones (g x a)) input L
    intro Y p v i h U _ B
    exact D p (a := fun y => (l (p y)).get (i y)) h U B
  apply numEq (len input A)
  intro x
  simp [List.length_flatMap,ones]

end OwfCommit.V19RoutineProofList
