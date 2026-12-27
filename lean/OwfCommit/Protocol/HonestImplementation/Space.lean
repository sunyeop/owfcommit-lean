import OwfCommit.Protocol.HonestImplementation.Phase

/-! Storage for consumed public history is released as each node record is appended. Space grows at most linearly in the encoded queue and initial history. -/
namespace OwfCommit.HonestImplementationSpace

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

theorem wire_le {m k : ℕ} (a : PublicTranscript m k) (p : ℕ) :
    (record (encodeFrom p a)).length ≤ (record (exchanges p a)).length := by
  induction m generalizing p with
  | zero => exact le_rfl
  | succ m ih =>
    change (Bits (k+m) × Bool) × PublicTranscript m k at a
    obtain ⟨⟨row,b⟩,a⟩ := a
    have e := ih a (p+1)
    simp only [size_record] at e
    simp only [size_record,encodeFrom,exchanges,List.length_cons,body_cons,List.length_append,
      GraphWire.frame_length,List.length_nil]
    omega

theorem space (l : List Done) (t : Transcript) :
    (encode (.live l t)).length = 2*(record t).length + total done l + 3 := by
  rw [encode,List.length_cons,List.length_append,GraphWire.frame_length,serial_size]
  omega

theorem output_cost (j : Job) (y : Bits j.spec.inputWidth)
    (a : PublicTranscript j.spec.challenges j.spec.outputWidth) :
    cost done ⟨j.id,j.spec.record y j.seed a⟩ + 2 ≤
      2*(record (exchanges 0 a)).length + 2*cost task j := by
  have e := wire_le a 0
  simp only [cost,task,spec,done,NodeSpec.record,TreeOpeningCodec.record,transcript_eq,pack_len,
    List.length_append,GraphWire.frame_length,List.length_ofFn,unary,ones,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

theorem compute_cost (j : Job) (l : List Done) (t : Transcript) (y : Bits j.spec.inputWidth) :
    (encode (compute j l t y)).length ≤ (encode (.live l t)).length + 2*cost task j := by
  by_cases e : report (j.spec.localRun y j.seed (t.take j.spec.rounds)) = [true]
  · obtain ⟨a,h⟩ := active _ _ _ e
    have q := output_cost j y a
    have sub := (j.spec.localRun_opening _ _ _ _ h).1
    rw [← sub] at q
    have joined := size_cat (t.take j.spec.rounds) (t.drop j.spec.rounds)
    rw [List.take_append_drop] at joined
    rw [success _ _ _ _ h,space,space,total_append,total_cons,show total done [] = 0 from rfl]
    omega
  · rw [pending _ _ _ _ e,space]
    exact (small ..).trans (by omega)

theorem step_cost (j : Job) (st : State) :
    (encode (step st j)).length ≤ (encode st).length + 2*cost task j := by
  cases st with
  | stop => exact Nat.le_add_right _ _
  | live l t =>
    rw [HonestImplementationPhase.step]
    cases getInput j l with
    | none =>
      change 1 ≤ (encode (.live l t)).length + _
      rw [space]
      omega
    | some y => exact compute_cost j l t y

theorem run_cost (l : List Job) (st : State) :
    (encode (l.foldl step st)).length ≤ (encode st).length + 2*total task l := by
  induction l generalizing st with
  | nil => exact Nat.le_add_right _ _
  | cons j l ih =>
    have b := step_cost j st
    rw [List.foldl_cons,total_cons]
    exact (ih _).trans (by omega)

theorem prefix_cost (l : List Job) (t : Transcript) (i : ℕ) :
    (encode ((l.take i).foldl step (.live [] t))).length ≤
      2*(record t).length + 3 + 2*(serial task l).length := by
  have k := total_append task (l.take i) (l.drop i)
  rw [List.take_append_drop] at k
  have b := run_cost (l.take i) (.live [] t)
  rw [space,show total done [] = 0 from rfl] at b
  rw [serial_size]
  omega

end OwfCommit.HonestImplementationSpace
