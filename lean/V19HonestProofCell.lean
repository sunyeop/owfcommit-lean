import V19HonestProofJobData
import V19RoutineProofStream

/-! The exact two disclosures and the image check as ordered streams of atomic descriptions. -/
namespace OwfCommit.V19HonestProofCell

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
open NativeHonestTree (Shape TwoPhaseTape NodeTape subtreeSize)
open NativeTape (Reader)
open V19RoutineProofSequence (cost total serial_size total_append)
open V19HonestProofJob (specCode readSpec)
open V19HonestProofTraverse (Traversal)
open V19HonestProofSplit (left_eq right_eq prefix_eq)
open V19HonestProofSpec (pick row)
open V19RoutineProofGather (measure)
open V19HonestProofTiles (Tile top list place shift rangeIds rootTile)
open V19RoutineProofData (many vector)
open V19HonestProofSweep (level)
open V19HonestProofTileCode (code placeCode)
open V19RoutineProofSequence (total_cons total_ofFn)
open V19HonestProofCompute (bound7)
open NativeTape.Reader (shapeOf)
open V19HonestProofTiles (place_map gather_map)
open V19RoutineProofSegments (span span_append segments segments_append)
open V19RoutineProofSequence (chunk_append chunk_cons)
open V19Parameters (inputWidth pad)
open V19HonestProofAtoms (Atom flatten leaf encode)
open V19HashProofValid (parts)
open V19HonestProofTapeRead (Post)
open V19HonestProofTileGrid (Layouts)
open V19HonestProofPreorder (Parts Pre)
open V19HonestProofAtomJobs (argFor first second parent jobs1 jobs2 root1 root2)
open V19RoutineProofStream (stream combine)
open V19HonestProofImages (skeleton expected)
open V19HonestProofForest (blank)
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
      V19RoutineProofGather.via,ih,expected,skeleton,firstEncode,V19RoutineProofGather.vector]
    simp only [initial,V19HonestProofAtoms.branch,Bool.false_eq_true,ite_false,
      List.length_ofFn,List.cons_append]

theorem first_eq (im : Word → Word) (l : List Done) (T : TwoPhaseTape) :
    stream (initCell im l) (flatten false T) = (T.firstOpening im l).map firstEncode := by
  induction T with
  | source j w p q =>
    rw [flatten,V19RoutineProofStream.single,TwoPhaseTape.firstOpening]
    simp only [initCell,leaf]
    cases l.find? (fun d => d.id == j) <;> rfl
  | parent j p q k ch ih =>
    rw [flatten,TwoPhaseTape.firstOpening]
    simp only [place,Bool.false_eq_true,ite_false,V19RoutineProofStream.cons]
    let a := V19HonestProofAtoms.branch j p q ch
    change combine ((l.find? (fun d => d.id == j)).map fun d => initial im a d.record) _ = _
    cases l.find? (fun d => d.id == j) with
    | none => rfl
    | some d =>
      apply V19RoutineProofStream.node _ firstEncode (FirstTree.parent d.record k)
        (initial im a d.record) ih
      intro v
      simp only [firstEncode,initial,a,V19HonestProofAtoms.branch,Bool.false_eq_true,
        ite_false,List.length_ofFn,List.cons_append]

theorem second_eq (im : Word → Word) (l t : List Done) (T : TwoPhaseTape) :
    stream (endCell l t) (flatten false T) = (T.opening im l t).map treeEncode := by
  induction T with
  | source j w p q =>
    rw [flatten,V19RoutineProofStream.single,TwoPhaseTape.opening]
    simp only [endCell,leaf]
    cases l.find? (fun d => d.id == j) <;> cases t.find? (fun d => d.id == j) <;> rfl
  | parent j p q k ch ih =>
    rw [flatten,TwoPhaseTape.opening]
    simp only [place,Bool.false_eq_true,ite_false,V19RoutineProofStream.cons,endCell,
      V19HonestProofAtoms.branch]
    cases l.find? (fun d => d.id == j) with
    | none => rfl
    | some d =>
      cases t.find? (fun z => z.id == j) with
      | none => rfl
      | some z =>
        exact V19RoutineProofStream.node _ treeEncode (Tree.parent d.record z.record k)
          (TreeOpeningCodec.record z.record) ih (fun _ => rfl)

end OwfCommit.V19HonestProofCell
