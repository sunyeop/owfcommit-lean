import OwfCommit.Machines.WordAlgorithms.Find

/-! Uniform constructors, indexing and elementwise transformations of finite lists. Both the list length and element widths can vary with the input. -/
namespace OwfCommit.WordAlgorithmData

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

variable {α β : Type} {X : Type} {r n : X → ℕ} {u : X → Word}
    {e : X → α → Word} {g : X → β → Word} {l : X → List α}
    {z : X → α} {f : X → α → β}

theorem singleton (input : Fits r u) (D : Computes r u (fun x => e x (z x))) :
    Data r u e (fun x => [z x]) :=
  WordAlgorithmSequence.push (e := e) (l := fun _ => []) (a := z) input
    (literal input [false]) D

theorem map (input : Fits r u) (L : Data r u e l)
    (D : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {a : Y → α},
      Fits (fun y => r (p y)) v → Computes (fun y => r (p y)) v (fun y => u (p y)) →
      Computes (fun y => r (p y)) v (fun y => e (p y) (a y)) →
      Computes (fun y => r (p y)) v (fun y => g (p y) (f (p y) (a y)))) :
    Data r u g (fun x => (l x).map (f x)) := by
  have C := WordAlgorithmSequence.count input L
  have A : Computes r u (fun x => (l x).flatMap fun a => frame (g x (f x a))) := by
    apply collect (g := fun x a => frame (g x (f x a))) input L
    intro Y p v i h V _ E
    exact wrap h (D p (a := fun y => (l (p y)).get (i y)) h V E)
  exact WordAlgorithmPair.mk input (numEq C (fun _ => by simp))
    (A.output (fun _ => by simp [chunk,List.flatMap_map]))

theorem vector (input : Fits r u) (N : Computes r u (digits n)) {b : ∀ x, Fin (n x) → α}
    (B : Given r u n (fun x i => e x (b x i))) :
    Data r u e (fun x => List.ofFn (b x)) := by
  have T := table (f := fun x i => frame (e x (b x i))) input N (wrap (room input N) B)
  refine WordAlgorithmPair.mk input (numEq N (fun _ => List.length_ofFn.symm)) (T.output ?_)
  intro x
  simp only [chunk,List.ofFn_eq_map,List.flatMap_map]

theorem many (input : Fits r u) (N : Computes r u (digits n))
    {a : ∀ x, Fin (n x) → List α}
    (B : Data (source n r) (extended n u) (fun i => e i.1) (fun i => a i.1 i.2)) :
    Data r u e (fun x => gather (a x)) := by
  have h := room input N
  have C := WordAlgorithmSum.sum (f := fun x i => (a x i).length) input N
    (WordAlgorithmSequence.count h B)
  have U := WordAlgorithmGather.words (w := fun x i => chunk (e x) (a x i)) input N
    (WordAlgorithmSequence.data h B)
  exact WordAlgorithmPair.mk input (numEq C (fun _ => (WordAlgorithmGather.measure _).symm))
    (U.output (fun _ => (WordAlgorithmGather.via ..).symm))

theorem select (input : Fits r u) (L : Data r u e l) {b : X → α → Bool}
    (D : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {a : Y → α},
      Fits (fun y => r (p y)) v → Computes (fun y => r (p y)) v (fun y => u (p y)) →
      Computes (fun y => r (p y)) v (fun y => e (p y) (a y)) →
      Bit (fun y => r (p y)) v (fun y => b (p y) (a y))) :
    Data r u e (fun x => (l x).filter (b x)) := by
  have emit (m : Bool) : Computes r u (fun x => (l x).flatMap (fun a =>
      if b x a then (if m then frame (e x a) else [true]) else [])) := by
    apply collect (g := fun x a => if b x a then (if m then frame (e x a) else [true]) else []) input L
    intro Y p v i h V _ E
    apply byBit h (D p (a := fun y => (l (p y)).get (i y)) h V E) _ (literal h [])
    cases m
    · exact literal h [true]
    · exact wrap h E
  refine WordAlgorithmPair.mk input ((emit false).output ?_) ((emit true).output ?_)
  · intro x
    simp only [digits,ones,Bool.false_eq_true,ite_false]
    induction l x with
    | nil => rfl
    | cons a l ih =>
      cases h : b x a <;> simp [h,List.replicate_succ,ih]
  · intro x
    simp only [chunk,ite_true]
    induction l x with
    | nil => rfl
    | cons a l ih =>
      cases h : b x a <;> simp [h,ih]

end OwfCommit.WordAlgorithmData
