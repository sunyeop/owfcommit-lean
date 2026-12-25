import V19HonestProofView

/-! The storage used by a parent is bounded by the sum of its child packets and a childless header. This also covers arity zero. -/
namespace OwfCommit.V19HonestProofAccount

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
open V19HonestProofToeplitz (asBits view)
open V19RoutineProofFold (fold)
open V19HonestProofPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open V19RoutineProofScan (prefixLen)
open V19HonestProofPrefix
open V19HonestProofNode (Node count trimWord)
open V19RoutineProofArray (front)
open V19HonestProofCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open V19HonestProofForest (nodes)
open V19RoutineProofGather (gather histories every same)
open NativeHonestTree (expand secondRecords TwoPhaseTape)
open V19HonestProofForest (blank)
open V19HonestProofImages (outline expected expand_wire)
open V19HonestProofView (low high later packet Has View toWire)
open V19RoutineProofGather (size_cat size_many measure)
open V19RoutineProofSequence (cost total serial Data)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open V19HonestProofView (firstMark secondMark)
open V19HonestProofStamp (observed)

variable {a : ℕ} (p q : NodeRecord) (v : Fin a → Tree)

theorem low_parent : low (.parent p q a v) = gather (fun i => low (v i)) := by
  simp only [low,FirstTree.ofTree,NativeHonestTree.FirstTree.sources,toWire]
  exact V19RoutineProofGather.via _ _

theorem high_parent : high (.parent p q a v) =
    gather (fun i => high (v i)) ++ expand p.transcript := by
  simp only [high,FirstTree.ofTree,NativeHonestTree.FirstTree.parents,toWire,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact congrArg (· ++ expand p.transcript) (V19RoutineProofGather.via _ _)

theorem later_parent : later (.parent p q a v) =
    gather (fun i => later (v i)) ++ expand q.transcript := by
  simp only [later,secondRecords,toWire,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  exact congrArg (· ++ expand q.transcript) (V19RoutineProofGather.via _ _)

theorem outline_parent : outline (FirstTree.ofTree (.parent p q a v)) =
    true :: (TreeOpeningCodec.record blank ++ unary a ++
      gather (fun i => outline (FirstTree.ofTree (v i)))) := by
  rw [← V19RoutineProofGather.vector]
  rfl

theorem size_high (p : NodeRecord) (w : Fin a → Transcript) :
    (record (gather w ++ expand p.transcript)).length + a =
      (∑ i, (record (w i)).length) + (record (expand p.transcript)).length := by
  have := size_cat (gather w) (expand p.transcript)
  have := size_many w
  omega

def zero (p q : NodeRecord) : Tree := .parent p q 0 Fin.elim0


theorem first_mark : firstMark (.parent p q a v) =
    true :: (TreeOpeningCodec.record (observed (childInput Tree.firstIndex v).length p) ++ unary a ++
      gather (fun i => firstMark (v i))) := by
  rw [← V19RoutineProofGather.vector]
  simp only [firstMark,FirstTree.ofTree,V19HonestProofStamp.first,firstEncode,
    FirstTree.ofTree_index,childInput]

theorem second_mark : secondMark (.parent p q a v) =
    true :: (TreeOpeningCodec.record (observed (childInput Tree.secondIndex v).length q) ++ unary a ++
      gather (fun i => secondMark (v i))) := by
  rw [← V19RoutineProofGather.vector]
  rfl

theorem first_length : (firstMark (.parent p q a v)).length =
    ((∑ i, (v i).firstIndex.length) + (TreeOpeningCodec.record (observed 0 p)).length +
      (unary a).length + (∑ i, (firstMark (v i)).length)) + 1 := by
  rw [first_mark,List.length_cons,List.length_append,List.length_append,
    V19HonestProofStampCode.observed_length,V19RoutineProofGather.measure]
  rw [show childInput Tree.firstIndex v = gather (fun i => (v i).firstIndex) from rfl,
    V19RoutineProofGather.measure]

theorem second_length : (secondMark (.parent p q a v)).length =
    ((∑ i, (v i).secondIndex.length) + (TreeOpeningCodec.record (observed 0 q)).length +
      (unary a).length + (∑ i, (secondMark (v i)).length)) + 1 := by
  rw [second_mark,List.length_cons,List.length_append,List.length_append,
    V19HonestProofStampCode.observed_length,V19RoutineProofGather.measure]
  rw [show childInput Tree.secondIndex v = gather (fun i => (v i).secondIndex) from rfl,
    V19RoutineProofGather.measure]

theorem parent_cost (H : Primitives) :
    cost (packet H) (.parent p q a v) ≤
      cost (packet H) (zero p q) + ∑ i, cost (packet H) (v i) := by
  simp only [zero,V19HonestProofView.weight,low_parent,high_parent,later_parent,
    outline_parent,first_length,second_length,Tree.firstIndex,Tree.secondIndex]
  have L := size_many (fun i => low (v i))
  have G := size_high p (fun i => high (v i))
  have T := size_high q (fun i => later (v i))
  have E := size_many (fun i : Fin 0 => low (Fin.elim0 i))
  have F := size_high p (fun i : Fin 0 => high (Fin.elim0 i))
  have R := size_high q (fun i : Fin 0 => later (Fin.elim0 i))
  simp only [FirstTree.ofTree,firstEncode,treeEncode,unary,List.length_cons,List.length_append,
    List.length_replicate,List.length_nil,GraphWire.encodeVector_length,id_eq,V19RoutineProofGather.measure,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Finset.univ_eq_empty,Finset.sum_empty] at *
  omega

end OwfCommit.V19HonestProofAccount
