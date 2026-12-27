import OwfCommit.Protocol.HonestImplementation.JobData
import OwfCommit.Machines.WordAlgorithms.Stream

/-! The exact two disclosures and the image check as ordered streams of atomic descriptions. -/
namespace OwfCommit.HonestImplementationCell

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
open NativeHonestTree (Shape TwoPhaseTape NodeTape subtreeSize)
open NativeTape (Reader)
open WordAlgorithmSequence (cost total serial_size total_append)
open HonestImplementationJob (specCode readSpec)
open HonestImplementationTraverse (Traversal)
open HonestImplementationSplit (left_eq right_eq prefix_eq)
open HonestImplementationSpec (pick row)
open WordAlgorithmGather (measure)
open HonestImplementationTiles (Tile top list place shift rangeIds rootTile)
open WordAlgorithmData (many vector)
open HonestImplementationSweep (level)
open HonestImplementationTileCode (code placeCode)
open WordAlgorithmSequence (total_cons total_ofFn)
open HonestImplementationCompute (bound7)
open NativeTape.Reader (shapeOf)
open HonestImplementationTiles (place_map gather_map)
open WordAlgorithmSegments (span span_append segments segments_append)
open WordAlgorithmSequence (chunk_append chunk_cons)
open ThresholdParameters (inputWidth pad)
open HonestImplementationAtoms (Atom flatten leaf encode)
open IndexedHashCircuitValid (parts)
open HonestImplementationTapeRead (Post)
open HonestImplementationTileGrid (Layouts)
open HonestImplementationPreorder (Parts Pre)
open HonestImplementationAtomJobs (argFor first second parent jobs1 jobs2 root1 root2)
open WordAlgorithmStream (stream combine)
open HonestImplementationImages (skeleton expected)
open HonestImplementationForest (blank)
open TreeOpeningCodec (firstEncode treeEncode unary)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def initial (im : Word → Word) (a : Atom) (r : NodeRecord) :=
  if a.tile.leaf then false :: (TreeOpeningCodec.record r ++ frame (im a.preimage))
  else true :: (TreeOpeningCodec.record r ++ unary a.tile.children.length)

def finalPart (a : Atom) (r : NodeRecord) :=
  if a.tile.leaf then TreeOpeningCodec.record r ++ frame a.preimage
  else TreeOpeningCodec.record r

def initCell (im : Word → Word) (l : List Done) (a : Atom) :=
  (l.find? (fun d => d.id == a.tile.id)).map (fun d => initial im a d.record)

def endCell (l t : List Done) (a : Atom) : Option Word := do
  let _ ← l.find? (fun d => d.id == a.tile.id)
  let d ← t.find? (fun d => d.id == a.tile.id)
  return finalPart a d.record

theorem expected_eq (im : Word → Word) (T : TwoPhaseTape) :
    (flatten false T).flatMap (fun a => initial im a blank) = expected im T := by
  induction T with
  | source j w p q =>
    simp only [flatten,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  | parent j p q k ch ih =>
    simp only [flatten,place,Bool.false_eq_true,ite_false,List.flatMap_cons,
      WordAlgorithmGather.via,ih,expected,skeleton,firstEncode,WordAlgorithmGather.vector]
    simp only [initial,HonestImplementationAtoms.branch,Bool.false_eq_true,ite_false,
      List.length_ofFn,List.cons_append]

theorem first_eq (im : Word → Word) (l : List Done) (T : TwoPhaseTape) :
    stream (initCell im l) (flatten false T) = (T.firstOpening im l).map firstEncode := by
  induction T with
  | source j w p q =>
    rw [flatten,WordAlgorithmStream.single,TwoPhaseTape.firstOpening]
    simp only [initCell,leaf]
    cases l.find? (fun d => d.id == j) <;> rfl
  | parent j p q k ch ih =>
    rw [flatten,TwoPhaseTape.firstOpening]
    simp only [place,Bool.false_eq_true,ite_false,WordAlgorithmStream.cons]
    let a := HonestImplementationAtoms.branch j p q ch
    change combine ((l.find? (fun d => d.id == j)).map fun d => initial im a d.record) _ = _
    cases l.find? (fun d => d.id == j) with
    | none => rfl
    | some d =>
      apply WordAlgorithmStream.node _ firstEncode (FirstTree.parent d.record k)
        (initial im a d.record) ih
      intro v
      simp only [firstEncode,initial,a,HonestImplementationAtoms.branch,Bool.false_eq_true,
        ite_false,List.length_ofFn,List.cons_append]

theorem second_eq (im : Word → Word) (l t : List Done) (T : TwoPhaseTape) :
    stream (endCell l t) (flatten false T) = (T.opening im l t).map treeEncode := by
  induction T with
  | source j w p q =>
    rw [flatten,WordAlgorithmStream.single,TwoPhaseTape.opening]
    simp only [endCell,leaf]
    cases l.find? (fun d => d.id == j) <;> cases t.find? (fun d => d.id == j) <;> rfl
  | parent j p q k ch ih =>
    rw [flatten,TwoPhaseTape.opening]
    simp only [place,Bool.false_eq_true,ite_false,WordAlgorithmStream.cons,endCell,
      HonestImplementationAtoms.branch]
    cases l.find? (fun d => d.id == j) with
    | none => rfl
    | some d =>
      cases t.find? (fun z => z.id == j) with
      | none => rfl
      | some z =>
        exact WordAlgorithmStream.node _ treeEncode (Tree.parent d.record z.record k)
          (TreeOpeningCodec.record z.record) ih (fun _ => rfl)

end OwfCommit.HonestImplementationCell
