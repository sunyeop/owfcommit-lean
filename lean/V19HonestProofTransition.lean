import V19HonestProofPhase

/-! One actual job step. Only the successful branch decodes a record and advances the history. -/
namespace OwfCommit.V19HonestProofTransition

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
  exact concatenate input L (V19RoutineProofSequence.push (a := d) input E D)

theorem restricted (J : Task r u j) {Y : Type} (p : Y → X) :
    Task (fun i => r (p i)) (fun i => u (p i)) (fun i => j (p i)) :=
  ⟨J.identifier.restrict p,⟨J.spec.input.restrict p,J.spec.output.restrict p,J.spec.hash.restrict p⟩,
    J.seed.restrict p,J.source.restrict p⟩

theorem inputKnown (input : Fits r u) (J : Task r u j) (L : Data r u (fun _ => done) l)
    (P : History r u t) (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => encode (compute (j x) (l x) (t x) (y x))) := by
  have B := rounds input J
  have T := headPart input P B
  have H := V19HonestProofCompress.observe input J.spec Y J.seed T
  let g := fun x => (j x).spec.localRun (y x) (j x).seed ((t x).take (j x).spec.rounds)
  let ok := fun x => report (g x) = [true]
  apply branch input (V19RoutineProofEqual.words input H (literal input [true]))
  · let p := Subtype.val (p := ok)
    choose a ha using fun i : Subtype ok =>
      active (j i.1) ((t i.1).take (j i.1).spec.rounds) (y i.1) i.property
    have h := Poly.restrict input p
    have D := restricted J p
    have K := V19HonestProofCompress.completed h D.spec (Y.restrict p) D.seed (T.restrict p) ha
    let z := fun i => (⟨(j (p i)).id,(j (p i)).spec.record (y (p i)) (j (p i)).seed (a i)⟩ : Done)
    have A := saved (d := z) h (L.restrict p) (V19HonestProofJob.save (d := z) h D.identifier K)
    apply (live h A ((tailPart input P B).restrict p)).output
    intro i
    exact congrArg encode (success _ _ _ _ (ha i)).symm
  · let p := Subtype.val (p := fun x => ¬ ok x)
    exact (H.restrict p).output (fun i => (pending _ _ _ _ i.property).symm)

theorem action (input : Fits r u) (J : Task r u j) (L : Data r u (fun _ => done) l)
    (P : History r u t) :
    Computes r u (fun x => encode (step (.live (l x) (t x)) (j x))) := by
  apply defaultCase input (V19HonestProofChildren.checked input L J) (literal input [false])
  · intro x e
    simp [V19HonestProofPhase.step,e,encode]
  intro Y p y eq
  have h := Poly.restrict input p
  have D := restricted J p
  have K := V19HonestProofChildren.bits h (L.restrict p) D eq
  apply (inputKnown h D (L.restrict p) (P.restrict p) K).output
  intro i
  simp [V19HonestProofPhase.step,eq i]

end OwfCommit.V19HonestProofTransition
