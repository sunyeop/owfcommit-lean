import OwfCommit.Protocol.HonestImplementation.Atoms

/-! The flattened tape gives exactly the native sequence of jobs in each phase. -/
namespace OwfCommit.HonestImplementationAtomJobs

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
    have sm : source (HonestImplementationAtoms.branch j p q ch) = false := rfl
    have pm : parent (HonestImplementationAtoms.branch j p q ch) = true := rfl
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

end OwfCommit.HonestImplementationAtomJobs
