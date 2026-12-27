import OwfCommit.Protocol.HonestImplementation.Consume

/-! Postorder segment consumption exactly implements the dependent native tree reader. -/
namespace OwfCommit.HonestImplementationTreeBits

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
open HonestImplementationConsume (Good size valueSize segment)
open HonestImplementationTiles (place)
open NativeTape.Reader (tree bits seed tree_shape)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def sourceCode (n m : ℕ) := @pad n m

theorem source (n m j : ℕ) (p q : NodeSpec) :
    Good n m [⟨j,p,q,true,[]⟩] (tree (sourceCode n m) (.source j p q)) (flatten true) := by
  constructor
  · simp [span,HonestImplementationConsume.size,valueSize,tree,Reader.map,Reader.pair,Reader.bits,seed]
  · intro s w
    let b := p.seedWidth + q.seedWidth
    change Bits (n+b) at s
    rw [segments,segments,List.append_nil,List.take_left' (show (List.ofFn s).length =
      size n ⟨j,p,q,true,[]⟩ from List.length_ofFn)]
    simp only [HonestImplementationConsume.segment,valueSize,ite_true,b,
      left_eq,right_eq,tree,Reader.map,Reader.pair,Reader.bits,seed,Function.comp_apply,
      id_eq,flatten,chunk_cons,show chunk encode [] = [] from rfl,List.append_nil]
    rfl

def inner (j : ℕ) (kids : List ℕ) (z : NodeTape × NodeTape) : Atom :=
  ⟨⟨j,z.1.spec,z.2.spec,false,kids⟩,[],z.1.seed,z.2.seed⟩

theorem parent (n m j : ℕ) (p q : NodeSpec) (kids : List ℕ) :
    Good n m [⟨j,p,q,false,kids⟩] ((seed p).pair (seed q)) (fun z => [inner j kids z]) := by
  constructor
  · simp [span,HonestImplementationConsume.size,valueSize,Reader.map,Reader.pair,Reader.bits,seed]
  · intro s w
    change Bits (p.seedWidth + q.seedWidth) at s
    rw [segments,segments,List.append_nil,List.take_left' (show (List.ofFn s).length =
      size n ⟨j,p,q,false,kids⟩ by simp [HonestImplementationConsume.size,valueSize])]
    simp only [HonestImplementationConsume.segment,valueSize,Bool.false_eq_true,ite_false,List.drop_zero,left_eq,right_eq,
      Reader.map,Reader.pair,Reader.bits,seed,Function.comp_apply,id_eq,
      chunk_cons,show chunk encode [] = [] from rfl,List.append_nil]
    rfl

theorem correct (n m : ℕ) (F : Shape) :
    Good n m (list true F) (tree (sourceCode n m) F) (flatten true) := by
  induction F with
  | source j p q => exact source n m j p q
  | parent j p q k ch ih =>
    have A := HonestImplementationConsume.vector ih
    have B := parent n m j p q (List.ofFn fun i => top (ch i))
    rw [list,tree]
    apply (A.pair B).map
    intro s
    let U := (Reader.vec k (fun i => tree (sourceCode n m) (ch i))).read
      (splitTape _ ((seed p).pair (seed q)).width s).1
    have eq (i : Fin k) : shapeOf (U i) = ch i :=
      Reader.vec_all (fun i => tree (sourceCode n m) (ch i)) (fun i a => shapeOf a = ch i)
        (fun i => tree_shape _ _) _ i
    let V := ((seed p).pair (seed q)).read (splitTape _ _ s).2
    change gather (fun i => flatten true (U i)) ++ [inner j _ V] =
      flatten true (.parent j V.1 V.2 k U)
    exact congrArg (fun kids => gather (fun i => flatten true (U i)) ++ [inner j kids V])
      (congrArg List.ofFn (funext fun i => congrArg top (eq i).symm))

end OwfCommit.HonestImplementationTreeBits
