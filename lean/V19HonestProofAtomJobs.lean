import V19HonestProofAtoms

/-! The flattened tape gives exactly the native sequence of jobs in each phase. -/
namespace OwfCommit.V19HonestProofAtomJobs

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def source (a : Atom) := a.tile.leaf
def parent (a : Atom) := !a.tile.leaf

def argFor (im : Word → Word) (a : Atom) : Input :=
  if a.tile.leaf then .source (im a.preimage) else .children a.tile.children

def first (im : Word → Word) (a : Atom) : Job :=
  ⟨a.tile.id,a.tile.first,argFor im a,a.first⟩

def second (a : Atom) : Job := ⟨a.tile.id,a.tile.second,argFor id a,a.second⟩

theorem root1 (im : Word → Word) (T : TwoPhaseTape) :
    (T.firstTree im).id = top (shapeOf T) := by cases T <;> rfl

theorem root2 (T : TwoPhaseTape) : T.secondTree.id = top (shapeOf T) := by cases T <;> rfl

theorem gather_filter {α : Type} {k : ℕ} (p : α → Bool) (a : Fin k → List α) :
    (gather a).filter p = gather (fun i => (a i).filter p) := by
  simp [gather,List.filter_flatten,List.map_ofFn,Function.comp_def]

theorem jobs1 (im : Word → Word) (T : TwoPhaseTape) :
    ((flatten true T).filter source).map (first im) = (T.firstTree im).sources ∧
    ((flatten true T).filter parent).map (first im) = (T.firstTree im).parents := by
  induction T with
  | source => exact ⟨rfl,rfl⟩
  | parent j p q k ch ih =>
    have h (i : Fin k) := (ih i).1
    have v (i : Fin k) := (ih i).2
    have sm : source (V19HonestProofAtoms.branch j p q ch) = false := rfl
    have pm : parent (V19HonestProofAtoms.branch j p q ch) = true := rfl
    constructor
    · simp only [flatten,place,ite_true,List.filter_append,gather_filter,List.filter_cons,
        sm,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil,gather_map,h,
        TwoPhaseTape.firstTree,NativeHonestTree.Tree.join,NativeHonestTree.Tree.sources]
      rfl
    · simp only [flatten,place,ite_true,List.filter_append,gather_filter,List.filter_cons,
        pm,List.filter_nil,List.map_append,gather_map,v,
        TwoPhaseTape.firstTree,NativeHonestTree.Tree.join,NativeHonestTree.Tree.parents,root1]
      rfl

theorem jobs2 (T : TwoPhaseTape) :
    (flatten true T).map second = T.secondTree.postorder := by
  induction T with
  | source => rfl
  | parent j p q k ch ih =>
    simp only [flatten,place,ite_true,List.map_append,gather_map,ih,TwoPhaseTape.secondTree,
      NativeHonestTree.Tree.join,NativeHonestTree.Tree.postorder,root2]
    rfl

end OwfCommit.V19HonestProofAtomJobs
