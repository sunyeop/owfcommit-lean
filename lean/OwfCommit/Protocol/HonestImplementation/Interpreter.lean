import OwfCommit.Protocol.HonestImplementation.Transition
import OwfCommit.Protocol.HonestImplementation.Space

/-! Execute any finite native job queue on any wire. The same interpreter returns the exact sender message and the tagged completion log. -/
namespace OwfCommit.HonestImplementationInterpreter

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
open NativeHonestTree (Input)
open HonestImplementationJob (task arg done spec Task unpack)
open HonestImplementationCompress (compress)
open HonestImplementationProgress (report)
open WordAlgorithmMapM (tag_drop)
open HonestImplementationChildren (getInput)
open WordAlgorithmSequence (cost total)
open HonestImplementationPrefix (transcript_eq)
open WordAlgorithmGather (size_cat size_record)
open TreeOpeningCodec (unary)
open NativeHonestTree (exchanges)
open HonestImplementationPhase (State encode outcome finish step compute pending success active)
open WordAlgorithmSequence (total_append serial_size total_cons)
open HonestImplementationProgress (small)
open WordAlgorithmTrace (body_cons)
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
  apply HonestImplementationCases.andThen input (HonestImplementationPeek.at_head input A) A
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
  obtain ⟨P,L⟩ := HonestImplementationTransition.access h B
  exact (go p h L P).output (fun i => congrArg (f (p i)) (eq i).symm)

theorem move (input : Fits r u) (A : Computes r u (fun x => encode (a x))) (J : Task r u j) :
    Computes r u (fun x => encode (step (a x) (j x))) := by
  apply onLive input A (fun x z => encode (step z (j x))) (fun _ _ => rfl)
  intro Y p d w h L P
  exact HonestImplementationTransition.action h (HonestImplementationTransition.restricted J p) L P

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
  have N := WordAlgorithmSequence.count input J
  have E : Data r u (fun _ => done) (fun _ => []) := literal input [false]
  have start : Computes r u (fun x => f x 0) := HonestImplementationTransition.live input E P
  have limit := (((const r 2).mul (fits_of_computes P input)).add (const r 3)).add
    ((const r 2).mul (fits_of_computes J input))
  let p := fun i : Range n => i.1
  have bd : Fits (source n r) (WordAlgorithmFold.state n f) :=
    (limit.restrict p).mono (fun _ => HonestImplementationSpace.prefix_cost ..)
  have D : Computes r u (fun x => f x (n x)) := by
    apply WordAlgorithmFold.fold (f := f) input N start bd
    intro h U I R
    have A := WordAlgorithmSequence.get (i := fun i => i.2) h (U.seq (J.restrict p)) I
    have B := HonestImplementationJob.decode (j := fun i => (jobs (p i)).get i.2) h A
    have H := move (a := fun i => trace (jobs i.1) (t i.1) i.2.val) h R B
    exact H.output (fun i => congrArg encode (advance _ _ i.2).symm)
  apply (close (a := fun x => trace (jobs x) (t x) (n x)) input D).output
  intro x
  simpa only [trace,n,List.take_length] using HonestImplementationPhase.operational (jobs x) [] (t x)

theorem send (input : Fits r u) (J : Data r u (fun _ => task) jobs) (P : History r u t) :
    Computes r u (fun x => NativeHonestTree.send (jobs x) (t x)) := by
  have R := execute input J P
  exact (byBit input (HonestImplementationPeek.at_head input R) (literal input [])
    (drop input R (number input 1))).output (fun _ => HonestImplementationPhase.message ..)

theorem completion (input : Fits r u) (J : Data r u (fun _ => task) jobs) (P : History r u t) :
    Found r u (fun _ => serial done) (fun x => NativeHonestTree.completion (jobs x) (t x)) := by
  have R := execute input J P
  exact (byBit input (HonestImplementationPeek.at_head input R) R (literal input [])).output
    (fun _ => HonestImplementationPhase.completed ..)

end OwfCommit.HonestImplementationInterpreter
