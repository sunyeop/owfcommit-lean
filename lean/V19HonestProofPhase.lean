import V19HonestProofChildren

/-! An iterative version of the native job interpreter, retaining completion records, residual history and terminal messages. -/
namespace OwfCommit.V19HonestProofPhase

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

inductive State where
  | live (records : List Done) (wire : Transcript)
  | stop (msg : Word)

def encode : State → Word
  | .live l t => true :: (frame (record t) ++ serial done l)
  | .stop w => false :: w

def finish : State → Word
  | .live l t => if t.isEmpty then true :: serial done l else [false]
  | .stop w => false :: w

def outcome : PhaseResult → Word
  | .send w => false :: w
  | .abort => [false]
  | .complete l => true :: serial done l

def compute (j : Job) (l : List Done) (t : Transcript) (y : Bits j.spec.inputWidth) : State :=
  match j.spec.localRun y j.seed (t.take j.spec.rounds) with
  | .abort => .stop []
  | .send w => .stop w
  | .complete a => .live (l ++ [⟨j.id,j.spec.record y j.seed a⟩]) (t.drop j.spec.rounds)

def step : State → Job → State
  | .stop w, _ => .stop w
  | .live l t, j => ((getInput j l).map (compute j l t)).getD (.stop [])

theorem stopped (js : List Job) (v : Word) : js.foldl step (.stop v) = .stop v := by
  induction js with
  | nil => rfl
  | cons j js ih => exact ih

theorem operational (js : List Job) (l : List Done) (t : Transcript) :
    finish (js.foldl step (.live l t)) = outcome (NativeHonestTree.run js l t) := by
  induction js generalizing l t with
  | nil => cases t <;> rfl
  | cons j js ih =>
    rw [List.foldl_cons,step,NativeHonestTree.run]
    unfold getInput
    cases e : (j.input.read l).bind (decodeBits j.spec.inputWidth) with
    | none => simp [stopped,finish,outcome]
    | some y =>
      simp only [Option.map_some,Option.getD_some,compute]
      cases h : j.spec.localRun y j.seed (t.take j.spec.rounds) with
      | abort => rw [stopped]; rfl
      | send => rw [stopped]; rfl
      | complete a => exact ih _ _

theorem message (js : List Job) (t : Transcript) :
    let v := outcome (NativeHonestTree.run js [] t)
    (if V19HonestProofPeek.single v then [] else v.drop 1) = NativeHonestTree.send js t := by
  unfold NativeHonestTree.send
  cases NativeHonestTree.run js [] t <;> rfl

theorem completed (js : List Job) (t : Transcript) :
    let v := outcome (NativeHonestTree.run js [] t)
    (if V19HonestProofPeek.single v then v else []) = tag (serial done) (NativeHonestTree.completion js t) := by
  unfold NativeHonestTree.completion
  cases NativeHonestTree.run js [] t <;> rfl

theorem active (j : Job) (t : Transcript) (y : Bits j.spec.inputWidth)
    (h : report (j.spec.localRun y j.seed t) = [true]) :
    ∃ a, j.spec.localRun y j.seed t = .complete a := by
  cases e : j.spec.localRun y j.seed t <;> simp [e,report] at h ⊢

theorem pending (j : Job) (l : List Done) (t : Transcript) (y : Bits j.spec.inputWidth)
    (h : ¬ report (j.spec.localRun y j.seed (t.take j.spec.rounds)) = [true]) :
    encode (compute j l t y) = report (j.spec.localRun y j.seed (t.take j.spec.rounds)) := by
  unfold compute
  cases e : j.spec.localRun y j.seed (t.take j.spec.rounds) with
  | abort => rfl
  | send => rfl
  | complete => rw [e] at h; contradiction

theorem success (j : Job) (l : List Done) (t : Transcript) (y : Bits j.spec.inputWidth)
    {a : PublicTranscript j.spec.challenges j.spec.outputWidth}
    (h : j.spec.localRun y j.seed (t.take j.spec.rounds) = .complete a) :
    compute j l t y = .live (l ++ [⟨j.id,j.spec.record y j.seed a⟩]) (t.drop j.spec.rounds) := by
  rw [compute,h]

end OwfCommit.V19HonestProofPhase
