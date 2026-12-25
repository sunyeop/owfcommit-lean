import V19HonestProofConsume

/-! Postorder segment consumption exactly implements the dependent native tree reader. -/
namespace OwfCommit.V19HonestProofTreeBits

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
open V19HonestProofConsume (Good size valueSize segment)
open V19HonestProofTiles (place)
open NativeTape.Reader (tree bits seed tree_shape)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def sourceCode (n m : ℕ) := @pad n m

theorem source (n m j : ℕ) (p q : NodeSpec) :
    Good n m [⟨j,p,q,true,[]⟩] (tree (sourceCode n m) (.source j p q)) (flatten true) := by
  constructor
  · simp [span,V19HonestProofConsume.size,valueSize,tree,Reader.map,Reader.pair,Reader.bits,seed]
  · intro s w
    let b := p.seedWidth + q.seedWidth
    change Bits (n+b) at s
    rw [segments,segments,List.append_nil,List.take_left' (show (List.ofFn s).length =
      size n ⟨j,p,q,true,[]⟩ from List.length_ofFn)]
    simp only [V19HonestProofConsume.segment,valueSize,ite_true,b,
      left_eq,right_eq,tree,Reader.map,Reader.pair,Reader.bits,seed,Function.comp_apply,
      id_eq,flatten,chunk_cons,show chunk encode [] = [] from rfl,List.append_nil]
    rfl

def inner (j : ℕ) (kids : List ℕ) (z : NodeTape × NodeTape) : Atom :=
  ⟨⟨j,z.1.spec,z.2.spec,false,kids⟩,[],z.1.seed,z.2.seed⟩

theorem parent (n m j : ℕ) (p q : NodeSpec) (kids : List ℕ) :
    Good n m [⟨j,p,q,false,kids⟩] ((seed p).pair (seed q)) (fun z => [inner j kids z]) := by
  constructor
  · simp [span,V19HonestProofConsume.size,valueSize,Reader.map,Reader.pair,Reader.bits,seed]
  · intro s w
    change Bits (p.seedWidth + q.seedWidth) at s
    rw [segments,segments,List.append_nil,List.take_left' (show (List.ofFn s).length =
      size n ⟨j,p,q,false,kids⟩ by simp [V19HonestProofConsume.size,valueSize])]
    simp only [V19HonestProofConsume.segment,valueSize,Bool.false_eq_true,ite_false,List.drop_zero,left_eq,right_eq,
      Reader.map,Reader.pair,Reader.bits,seed,Function.comp_apply,id_eq,
      chunk_cons,show chunk encode [] = [] from rfl,List.append_nil]
    rfl

theorem correct (n m : ℕ) (F : Shape) :
    Good n m (list true F) (tree (sourceCode n m) F) (flatten true) := by
  induction F with
  | source j p q => exact source n m j p q
  | parent j p q k ch ih =>
    have A := V19HonestProofConsume.vector ih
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

end OwfCommit.V19HonestProofTreeBits
