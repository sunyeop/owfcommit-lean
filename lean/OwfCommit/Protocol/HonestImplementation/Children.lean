import OwfCommit.Protocol.HonestImplementation.Job
import OwfCommit.Machines.WordAlgorithms.MapM

/-! Compute the actual job input by looking up the first completed record for each child. Missing records or wrong widths reject the request. -/
namespace OwfCommit.HonestImplementationChildren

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u v : X → Word} {l : X → List Done}
    {a : X → Input} {ids : X → List ℕ} {j : X → Job} {t : X → Transcript}

theorem find (input : Fits r u) (L : Data r u (fun _ => done) l) (N : Computes r u (digits n)) :
    Found r u (fun _ => done) (fun x => (l x).find? (fun d => d.id == n x)) := by
  apply search (f := fun x d => d.id == n x) input L
  intro Y p w d h V D
  have I := (HonestImplementationJob.result (d := d) h D).1
  apply (natEq h I (V.seq (N.restrict p))).output
  intro y
  exact congrArg (fun z => [z]) (Bool.eq_iff_iff.mpr (by simp))

def key (d : Done) := d.record.index

theorem readKey (input : Fits r u) (L : Data r u (fun _ => done) l)
    (N : Computes r u (digits n)) :
    Found r u (fun _ => key) (fun x => (l x).find? (fun d => d.id == n x)) := by
  have D := find input L N
  apply defaultCase input (present input D) (literal input [])
  · intro x e
    simp [e,tag]
  intro Y p d eq
  have h := Poly.restrict input p
  have R := recover h (D.restrict p) eq
  have G := (HonestImplementationJob.result (d := d) h R).2
  have J := (HonestImplementationNode.parts h G).2.1
  exact (cat h (literal h [true]) J).output (fun y => by simp [eq y,tag,key])

theorem lookup (input : Fits r u) (L : Data r u (fun _ => done) l)
    (I : Data r u (fun _ => ones) ids) :
    Found r u (fun _ => id) (fun x => Input.read (l x) (.children (ids x))) := by
  let f := fun x i => (l x).find? (fun d => d.id == i)
  have A : Found r u (fun _ => id) (fun x =>
      ((ids x).mapM (f x)).map fun t => t.flatMap key) := by
    apply WordAlgorithmMapM.build (f := f) (v := fun _ => key) input I
    intro Y p w i h V D
    exact readKey (n := i) h (V.seq (L.restrict p)) D
  apply A.output
  intro x
  simp only [Input.read,f]
  cases (ids x).mapM (fun i => (l x).find? (fun d => d.id == i)) with
  | none => rfl
  | some s => simp [List.flatMap_def]; rfl

def parent : Input → Bool
  | .source _ => false
  | .children _ => true

def names : Input → List ℕ
  | .source _ => []
  | .children v => v

theorem read (input : Fits r u) (L : Data r u (fun _ => done) l)
    (A : Computes r u (fun x => arg (a x))) :
    Found r u (fun _ => id) (fun x => Input.read (l x) (a x)) := by
  have C : Bit r u (fun x => parent (a x)) := by
    apply (HonestImplementationPeek.at_head input A).output
    intro x
    dsimp only
    cases a x <;> rfl
  have T := drop input A (number input 1)
  apply byTest input C
  · intro Y p eq
    have e (y : Y) : a (p y) = .children (names (a (p y))) := by
      have yes := eq y
      cases h₀ : a (p y) with
      | source => rw [h₀] at yes; contradiction
      | children => rfl
    have h := Poly.restrict input p
    have B : Data (fun y => r (p y)) (fun y => u (p y)) (fun _ => ones)
        (fun y => names (a (p y))) := by
      apply (T.restrict p).output
      intro y
      rw [e y]
      rfl
    apply (lookup h (L.restrict p) B).output
    intro y
    dsimp only
    rw [e y]
    rfl
  · intro Y p eq
    have h := Poly.restrict input p
    apply (cat h (literal h [true]) (T.restrict p)).output
    intro y
    have E := eq y
    dsimp only at E ⊢
    cases e : a (p y) with
    | source => rfl
    | children => rw [e] at E; contradiction

def getInput (j : Job) (l : List Done) :=
  (j.input.read l).bind (decodeBits j.spec.inputWidth)

theorem checked (input : Fits r u) (L : Data r u (fun _ => done) l) (J : Task r u j) :
    Some r u (fun x => getInput (j x) (l x)) := by
  have D := read (a := fun x => (j x).input) input L J.source
  unfold getInput
  apply HonestImplementationCases.bindFlag input (present input D)
  intro Y p w eq
  have h := Poly.restrict input p
  exact HonestImplementationPeek.test h (J.spec.input.restrict p) (recover (e := fun _ => id) (a := w) h (D.restrict p) eq)

theorem bits (input : Fits r u) (L : Data r u (fun _ => done) l) (J : Task r u j)
    {y : ∀ x, Bits (j x).spec.inputWidth} (eq : ∀ x, getInput (j x) (l x) = some (y x)) :
    Computes r u (fun x => List.ofFn (y x)) := by
  have D := read (a := fun x => (j x).input) input L J.source
  choose w hw he using fun x => Option.bind_eq_some_iff.mp (eq x)
  exact (recover input D hw).output (fun x => CopySetup.decodeBits_word (he x))

end OwfCommit.HonestImplementationChildren
