import OwfCommit.Protocol.HonestImplementation.Phase

/-! One actual job step. Only the successful branch decodes a record and advances the history. -/
namespace OwfCommit.HonestImplementationTransition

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

theorem live (input : Fits r u) (L : Data r u (fun _ => done) l) (P : History r u t) :
    Computes r u (fun x => encode (.live (l x) (t x))) :=
  cat input (literal input [true]) (cat input (wrap input P) L)

theorem access (input : Fits r u)
    (A : Computes r u (fun x => encode (.live (l x) (t x)))) :
    History r u t ∧ Data r u (fun _ => done) l :=
  project (v := fun x => record (t x)) (w := fun x => serial done (l x)) input
    (drop input A (number input 1))

theorem rounds (input : Fits r u) (J : Task r u j) :
    Computes r u (digits fun x => (j x).spec.rounds) :=
  times input (number input 2) (challenges input J.spec)

theorem saved (input : Fits r u) (L : Data r u (fun _ => done) l)
    {d : X → Done} (D : Computes r u (fun x => done (d x))) :
    Data r u (fun _ => done) (fun x => l x ++ [d x]) := by
  have E : Data r u (fun _ => done) (fun _ => []) := literal input [false]
  exact concatenate input L (WordAlgorithmSequence.push (a := d) input E D)

theorem restricted (J : Task r u j) {Y : Type} (p : Y → X) :
    Task (fun i => r (p i)) (fun i => u (p i)) (fun i => j (p i)) :=
  ⟨J.identifier.restrict p,⟨J.spec.input.restrict p,J.spec.output.restrict p,J.spec.hash.restrict p⟩,
    J.seed.restrict p,J.source.restrict p⟩

theorem inputKnown (input : Fits r u) (J : Task r u j) (L : Data r u (fun _ => done) l)
    (P : History r u t) (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => encode (compute (j x) (l x) (t x) (y x))) := by
  have B := rounds input J
  have T := headPart input P B
  have H := HonestImplementationCompress.observe input J.spec Y J.seed T
  let g := fun x => (j x).spec.localRun (y x) (j x).seed ((t x).take (j x).spec.rounds)
  let ok := fun x => report (g x) = [true]
  apply branch input (WordAlgorithmEqual.words input H (literal input [true]))
  · let p := Subtype.val (p := ok)
    choose a ha using fun i : Subtype ok =>
      active (j i.1) ((t i.1).take (j i.1).spec.rounds) (y i.1) i.property
    have h := Poly.restrict input p
    have D := restricted J p
    have K := HonestImplementationCompress.completed h D.spec (Y.restrict p) D.seed (T.restrict p) ha
    let z := fun i => (⟨(j (p i)).id,(j (p i)).spec.record (y (p i)) (j (p i)).seed (a i)⟩ : Done)
    have A := saved (d := z) h (L.restrict p) (HonestImplementationJob.save (d := z) h D.identifier K)
    apply (live h A ((tailPart input P B).restrict p)).output
    intro i
    exact congrArg encode (success _ _ _ _ (ha i)).symm
  · let p := Subtype.val (p := fun x => ¬ ok x)
    exact (H.restrict p).output (fun i => (pending _ _ _ _ i.property).symm)

theorem action (input : Fits r u) (J : Task r u j) (L : Data r u (fun _ => done) l)
    (P : History r u t) :
    Computes r u (fun x => encode (step (.live (l x) (t x)) (j x))) := by
  apply defaultCase input (HonestImplementationChildren.checked input L J) (literal input [false])
  · intro x e
    simp [HonestImplementationPhase.step,e,encode]
  intro Y p y eq
  have h := Poly.restrict input p
  have D := restricted J p
  have K := HonestImplementationChildren.bits h (L.restrict p) D eq
  apply (inputKnown h D (L.restrict p) (P.restrict p) K).output
  intro i
  simp [HonestImplementationPhase.step,eq i]

end OwfCommit.HonestImplementationTransition
