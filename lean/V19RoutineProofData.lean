import V19RoutineProofFind

/-! Uniform constructors, indexing and elementwise transformations of finite lists. Both the list length and element widths can vary with the input. -/
namespace OwfCommit.V19RoutineProofData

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

variable {α β : Type} {X : Type} {r n : X → ℕ} {u : X → Word}
    {e : X → α → Word} {g : X → β → Word} {l : X → List α}
    {z : X → α} {f : X → α → β}

theorem singleton (input : Fits r u) (D : Computes r u (fun x => e x (z x))) :
    Data r u e (fun x => [z x]) :=
  V19RoutineProofSequence.push (e := e) (l := fun _ => []) (a := z) input
    (literal input [false]) D

theorem map (input : Fits r u) (L : Data r u e l)
    (D : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {a : Y → α},
      Fits (fun y => r (p y)) v → Computes (fun y => r (p y)) v (fun y => u (p y)) →
      Computes (fun y => r (p y)) v (fun y => e (p y) (a y)) →
      Computes (fun y => r (p y)) v (fun y => g (p y) (f (p y) (a y)))) :
    Data r u g (fun x => (l x).map (f x)) := by
  have C := V19RoutineProofSequence.count input L
  have A : Computes r u (fun x => (l x).flatMap fun a => frame (g x (f x a))) := by
    apply collect (g := fun x a => frame (g x (f x a))) input L
    intro Y p v i h V _ E
    exact wrap h (D p (a := fun y => (l (p y)).get (i y)) h V E)
  exact V19RoutineProofPair.mk input (numEq C (fun _ => by simp))
    (A.output (fun _ => by simp [chunk,List.flatMap_map]))

theorem vector (input : Fits r u) (N : Computes r u (digits n)) {b : ∀ x, Fin (n x) → α}
    (B : Given r u n (fun x i => e x (b x i))) :
    Data r u e (fun x => List.ofFn (b x)) := by
  have T := table (f := fun x i => frame (e x (b x i))) input N (wrap (room input N) B)
  refine V19RoutineProofPair.mk input (numEq N (fun _ => List.length_ofFn.symm)) (T.output ?_)
  intro x
  simp only [chunk,List.ofFn_eq_map,List.flatMap_map]

theorem many (input : Fits r u) (N : Computes r u (digits n))
    {a : ∀ x, Fin (n x) → List α}
    (B : Data (source n r) (extended n u) (fun i => e i.1) (fun i => a i.1 i.2)) :
    Data r u e (fun x => gather (a x)) := by
  have h := room input N
  have C := V19RoutineProofSum.sum (f := fun x i => (a x i).length) input N
    (V19RoutineProofSequence.count h B)
  have U := V19RoutineProofGather.words (w := fun x i => chunk (e x) (a x i)) input N
    (V19RoutineProofSequence.data h B)
  exact V19RoutineProofPair.mk input (numEq C (fun _ => (V19RoutineProofGather.measure _).symm))
    (U.output (fun _ => (V19RoutineProofGather.via ..).symm))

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
  refine V19RoutineProofPair.mk input ((emit false).output ?_) ((emit true).output ?_)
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

end OwfCommit.V19RoutineProofData
