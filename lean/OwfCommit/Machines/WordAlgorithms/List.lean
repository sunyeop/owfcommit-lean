import OwfCommit.Machines.WordAlgorithms.Sequence
import OwfCommit.Machines.WordAlgorithms.Gather
import OwfCommit.Protocol.HonestImplementation.Peek

/-! Polynomial routines for framed lists. The range passed to a flat map knows both the index and the encoded element. -/
namespace OwfCommit.WordAlgorithmList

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α : Type} {X : Type} {r j : X → ℕ} {u : X → Word}
    {e : X → α → Word} {l t : X → List α}

theorem prefix_data (e : α → Word) (l : List α) (j : ℕ) :
    (chunk e l).take ((chunk e l).length - (chunk e (l.drop j)).length) =
      chunk e (l.take j) := by
  have eq : chunk e l = chunk e (l.take j) ++ chunk e (l.drop j) := by
    rw [← WordAlgorithmSequence.chunk_append,List.take_append_drop]
  rw [eq,List.length_append,Nat.add_sub_cancel,List.take_left]

theorem prefixPart (input : Fits r u) (L : Data r u e l) (J : Computes r u (digits j)) :
    Data r u e (fun x => (l x).take (j x)) := by
  have T := WordAlgorithmSequence.tail input L J
  have W := WordAlgorithmSequence.data input L
  have R := WordAlgorithmSequence.data input T
  refine WordAlgorithmPair.mk input
    (numEq (minus input (WordAlgorithmSequence.count input L)
      (WordAlgorithmSequence.count input T)) ?_)
    ((take input W (minus input (len input W) (len input R))).output (fun _ => prefix_data ..))
  intro x
  rw [List.length_drop,List.length_take]
  omega

theorem concatenate (input : Fits r u) (L : Data r u e l) (T : Data r u e t) :
    Data r u e (fun x => l x ++ t x) :=
  WordAlgorithmPair.mk input
    (numEq (plus input (WordAlgorithmSequence.count input L)
      (WordAlgorithmSequence.count input T)) (fun _ => List.length_append.symm))
    ((cat input (WordAlgorithmSequence.data input L) (WordAlgorithmSequence.data input T)).output
      (fun _ => (WordAlgorithmSequence.chunk_append ..).symm))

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
  have N := WordAlgorithmSequence.count input L
  let p := fun i : Range (fun x => (l x).length) => i.1
  have h := room input N
  have V := WordAlgorithmPair.tail h
  have J := GateArithmeticTable.index input N
  have A := WordAlgorithmSequence.get (i := fun i => i.2) h (V.seq (L.restrict p)) J
  have B := D p (i := fun i => i.2) h V J A
  exact (WordAlgorithmGather.words input N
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

end OwfCommit.WordAlgorithmList
