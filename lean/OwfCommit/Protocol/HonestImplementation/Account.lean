import OwfCommit.Protocol.HonestImplementation.View

/-! The storage used by a parent is bounded by the sum of its child packets and a childless header. This also covers arity zero. -/
namespace OwfCommit.HonestImplementationAccount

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
open HonestImplementationToeplitz (asBits view)
open WordAlgorithmFold (fold)
open HonestImplementationPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open WordAlgorithmScan (prefixLen)
open HonestImplementationPrefix
open HonestImplementationNode (Node count trimWord)
open WordAlgorithmArray (front)
open HonestImplementationCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open HonestImplementationForest (nodes)
open WordAlgorithmGather (gather histories every same)
open NativeHonestTree (expand secondRecords TwoPhaseTape)
open HonestImplementationForest (blank)
open HonestImplementationImages (outline expected expand_wire)
open HonestImplementationView (low high later packet Has View toWire)
open WordAlgorithmGather (size_cat size_many measure)
open WordAlgorithmSequence (cost total serial Data)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open HonestImplementationView (firstMark secondMark)
open HonestImplementationStamp (observed)

variable {a : ℕ} (p q : NodeRecord) (v : Fin a → Tree)

theorem low_parent : low (.parent p q a v) = gather (fun i => low (v i)) := by
  simp only [low,FirstTree.ofTree,NativeHonestTree.FirstTree.sources,toWire]
  exact WordAlgorithmGather.via _ _

theorem high_parent : high (.parent p q a v) =
    gather (fun i => high (v i)) ++ expand p.transcript := by
  simp only [high,FirstTree.ofTree,NativeHonestTree.FirstTree.parents,toWire,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact congrArg (· ++ expand p.transcript) (WordAlgorithmGather.via _ _)

theorem later_parent : later (.parent p q a v) =
    gather (fun i => later (v i)) ++ expand q.transcript := by
  simp only [later,secondRecords,toWire,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  exact congrArg (· ++ expand q.transcript) (WordAlgorithmGather.via _ _)

theorem outline_parent : outline (FirstTree.ofTree (.parent p q a v)) =
    true :: (TreeOpeningCodec.record blank ++ unary a ++
      gather (fun i => outline (FirstTree.ofTree (v i)))) := by
  rw [← WordAlgorithmGather.vector]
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
  rw [← WordAlgorithmGather.vector]
  simp only [firstMark,FirstTree.ofTree,HonestImplementationStamp.first,firstEncode,
    FirstTree.ofTree_index,childInput]

theorem second_mark : secondMark (.parent p q a v) =
    true :: (TreeOpeningCodec.record (observed (childInput Tree.secondIndex v).length q) ++ unary a ++
      gather (fun i => secondMark (v i))) := by
  rw [← WordAlgorithmGather.vector]
  rfl

theorem first_length : (firstMark (.parent p q a v)).length =
    ((∑ i, (v i).firstIndex.length) + (TreeOpeningCodec.record (observed 0 p)).length +
      (unary a).length + (∑ i, (firstMark (v i)).length)) + 1 := by
  rw [first_mark,List.length_cons,List.length_append,List.length_append,
    HonestImplementationStampCode.observed_length,WordAlgorithmGather.measure]
  rw [show childInput Tree.firstIndex v = gather (fun i => (v i).firstIndex) from rfl,
    WordAlgorithmGather.measure]

theorem second_length : (secondMark (.parent p q a v)).length =
    ((∑ i, (v i).secondIndex.length) + (TreeOpeningCodec.record (observed 0 q)).length +
      (unary a).length + (∑ i, (secondMark (v i)).length)) + 1 := by
  rw [second_mark,List.length_cons,List.length_append,List.length_append,
    HonestImplementationStampCode.observed_length,WordAlgorithmGather.measure]
  rw [show childInput Tree.secondIndex v = gather (fun i => (v i).secondIndex) from rfl,
    WordAlgorithmGather.measure]

theorem parent_cost (H : Primitives) :
    cost (packet H) (.parent p q a v) ≤
      cost (packet H) (zero p q) + ∑ i, cost (packet H) (v i) := by
  simp only [zero,HonestImplementationView.weight,low_parent,high_parent,later_parent,
    outline_parent,first_length,second_length,Tree.firstIndex,Tree.secondIndex]
  have L := size_many (fun i => low (v i))
  have G := size_high p (fun i => high (v i))
  have T := size_high q (fun i => later (v i))
  have E := size_many (fun i : Fin 0 => low (Fin.elim0 i))
  have F := size_high p (fun i : Fin 0 => high (Fin.elim0 i))
  have R := size_high q (fun i : Fin 0 => later (Fin.elim0 i))
  simp only [FirstTree.ofTree,firstEncode,treeEncode,unary,List.length_cons,List.length_append,
    List.length_replicate,List.length_nil,GraphWire.encodeVector_length,id_eq,WordAlgorithmGather.measure,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Finset.univ_eq_empty,Finset.sum_empty] at *
  omega

end OwfCommit.HonestImplementationAccount
