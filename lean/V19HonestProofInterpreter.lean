import V19HonestProofTransition
import V19HonestProofSpace

/-! Execute any finite native job queue on any wire. The same interpreter returns the exact sender message and the tagged completion log. -/
namespace OwfCommit.V19HonestProofInterpreter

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
open NativeHonestTree (Input)
open V19HonestProofJob (task arg done spec Task unpack)
open V19HonestProofCompress (compress)
open V19HonestProofProgress (report)
open V19RoutineProofMapM (tag_drop)
open V19HonestProofChildren (getInput)
open V19RoutineProofSequence (cost total)
open V19HonestProofPrefix (transcript_eq)
open V19RoutineProofGather (size_cat size_record)
open TreeOpeningCodec (unary)
open NativeHonestTree (exchanges)
open V19HonestProofPhase (State encode outcome finish step compute pending success active)
open V19RoutineProofSequence (total_append serial_size total_cons)
open V19HonestProofProgress (small)
open V19RoutineProofTrace (body_cons)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u : X → Word} {l : X → List Done}
    {j : X → Job} {t : X → Transcript} {y : ∀ x, Bits (j x).spec.inputWidth} {a : X → State}
    {jobs : X → List Job}

theorem onLive (input : Fits r u) (A : Computes r u (fun x => encode (a x)))
    (f : X → State → Word)
    (quiet : ∀ x w, f x (.stop w) = encode (.stop w))
    (go : ∀ {Y : Type} (p : Y → X) {d : Y → List Done} {w : Y → Transcript},
      Fits (fun i => r (p i)) (fun i => u (p i)) →
      Data (fun i => r (p i)) (fun i => u (p i)) (fun _ => done) d →
      History (fun i => r (p i)) (fun i => u (p i)) w →
      Computes (fun i => r (p i)) (fun i => u (p i)) (fun i => f (p i) (.live (d i) (w i)))) :
    Computes r u (fun x => f x (a x)) := by
  apply V19HonestProofCases.andThen input (V19HonestProofPeek.at_head input A) A
  · intro x e
    cases eq : a x with
    | stop w => exact quiet _ _
    | live => rw [eq] at e; contradiction
  intro Y p e
  have h := Poly.restrict input p
  have ex (i : Y) : ∃ l t, a (p i) = .live l t := by
    have z := e i
    cases eq : a (p i) with
    | live l t => exact ⟨l,t,rfl⟩
    | stop => rw [eq] at z; contradiction
  choose l t eq using ex
  have B := (A.restrict p).output (fun i => congrArg encode (eq i))
  obtain ⟨P,L⟩ := V19HonestProofTransition.access h B
  exact (go p h L P).output (fun i => congrArg (f (p i)) (eq i).symm)

theorem move (input : Fits r u) (A : Computes r u (fun x => encode (a x))) (J : Task r u j) :
    Computes r u (fun x => encode (step (a x) (j x))) := by
  apply onLive input A (fun x z => encode (step z (j x))) (fun _ _ => rfl)
  intro Y p d w h L P
  exact V19HonestProofTransition.action h (V19HonestProofTransition.restricted J p) L P

theorem close (input : Fits r u) (A : Computes r u (fun x => encode (a x))) :
    Computes r u (fun x => finish (a x)) := by
  apply onLive input A (fun _ => finish) (fun _ _ => rfl)
  intro Y p d w h L P
  have K := natEq h (sizeOfTrace h P) (number h 0)
  apply (iteWord h K (cat h (literal h [true]) L) (literal h [false])).output
  intro i
  simp [finish]

def trace (js : List Job) (t : Transcript) (i : ℕ) := (js.take i).foldl step (.live [] t)

theorem advance (js : List Job) (t : Transcript) (i : Fin js.length) :
    trace js t (i.val+1) = step (trace js t i.val) (js.get i) := by
  rw [trace,List.take_succ_eq_append_getElem i.isLt,List.foldl_append]
  rfl

theorem execute (input : Fits r u) (J : Data r u (fun _ => task) jobs) (P : History r u t) :
    Computes r u (fun x => outcome (NativeHonestTree.run (jobs x) [] (t x))) := by
  let n := fun x => (jobs x).length
  let f := fun x i => encode (trace (jobs x) (t x) i)
  have N := V19RoutineProofSequence.count input J
  have E : Data r u (fun _ => done) (fun _ => []) := literal input [false]
  have start : Computes r u (fun x => f x 0) := V19HonestProofTransition.live input E P
  have limit := (((const r 2).mul (fits_of_computes P input)).add (const r 3)).add
    ((const r 2).mul (fits_of_computes J input))
  let p := fun i : Range n => i.1
  have bd : Fits (source n r) (V19RoutineProofFold.state n f) :=
    (limit.restrict p).mono (fun _ => V19HonestProofSpace.prefix_cost ..)
  have D : Computes r u (fun x => f x (n x)) := by
    apply V19RoutineProofFold.fold (f := f) input N start bd
    intro h U I R
    have A := V19RoutineProofSequence.get (i := fun i => i.2) h (U.seq (J.restrict p)) I
    have B := V19HonestProofJob.decode (j := fun i => (jobs (p i)).get i.2) h A
    have H := move (a := fun i => trace (jobs i.1) (t i.1) i.2.val) h R B
    exact H.output (fun i => congrArg encode (advance _ _ i.2).symm)
  apply (close (a := fun x => trace (jobs x) (t x) (n x)) input D).output
  intro x
  simpa only [trace,n,List.take_length] using V19HonestProofPhase.operational (jobs x) [] (t x)

theorem send (input : Fits r u) (J : Data r u (fun _ => task) jobs) (P : History r u t) :
    Computes r u (fun x => NativeHonestTree.send (jobs x) (t x)) := by
  have R := execute input J P
  exact (byBit input (V19HonestProofPeek.at_head input R) (literal input [])
    (drop input R (number input 1))).output (fun _ => V19HonestProofPhase.message ..)

theorem completion (input : Fits r u) (J : Data r u (fun _ => task) jobs) (P : History r u t) :
    Found r u (fun _ => serial done) (fun x => NativeHonestTree.completion (jobs x) (t x)) := by
  have R := execute input J P
  exact (byBit input (V19HonestProofPeek.at_head input R) R (literal input [])).output
    (fun _ => V19HonestProofPhase.completed ..)

end OwfCommit.V19HonestProofInterpreter
