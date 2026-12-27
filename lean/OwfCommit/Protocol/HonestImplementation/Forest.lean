import OwfCommit.Protocol.HonestImplementation.Cursor
import OwfCommit.Machines.WordAlgorithms.Sequence

/-! Entire tree reconstruction, including nullary internal nodes. One unit of fuel is used per token. -/
namespace OwfCommit.HonestImplementationForest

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def nodes : Tree → ℕ
  | .leaf .. => 1
  | .parent _ _ _ v => (∑ i, nodes (v i)) + 1

theorem nodes_le (t : Tree) : nodes t ≤ (firstEncode (FirstTree.ofTree t)).length := by
  induction t with
  | leaf => simp [nodes,FirstTree.ofTree,firstEncode]
  | parent p q a v ih =>
    simp only [nodes,FirstTree.ofTree,firstEncode,List.length_cons,List.length_append,
      GraphWire.encodeVector_length,id_eq]
    exact Nat.succ_le_succ ((Finset.sum_le_sum (fun i _ => ih i)).trans (Nat.le_add_left _ _))

theorem run_children {a : ℕ} (v : Fin a → Tree)
    (ih : ∀ i (c : Cursor) (m : ℕ),
      run (nodes (v i)+m) (beginAt (v i) c) = v i :: run m c)
    (c : Cursor) (m : ℕ) :
    run ((∑ i, nodes (v i))+m) (forest v c) = List.ofFn v ++ run m c := by
  induction a with
  | zero => simp [forest,encodeVector]
  | succ a loop =>
    rw [HonestImplementationCursor.forest_cons,Fin.sum_univ_succ,Nat.add_assoc,ih,List.ofFn_succ,
      List.cons_append]
    exact congrArg (v 0 :: ·) (loop (Fin.tail v) (fun i => ih i.succ))

theorem exact_run (t : Tree) (c : Cursor) (m : ℕ) :
    run (nodes t+m) (beginAt t c) = t :: run m c := by
  induction t generalizing c m with
  | leaf p q y x =>
    rw [nodes,Nat.add_comm,HonestImplementationCursor.run_leaf]
  | parent p q a v ih =>
    rw [nodes,Nat.succ_add,HonestImplementationCursor.run_parent,run_children v ih,
      HonestImplementationCursor.merge_append]

def read (w v : Word) := run w.length (w,v)

theorem read_encode (t : Tree) (s : Word) :
    read (firstEncode (FirstTree.ofTree t)) (treeEncode t ++ s) = [t] := by
  let w := firstEncode (FirstTree.ofTree t)
  have h := exact_run t ([],s) (w.length-nodes t)
  rw [Nat.add_sub_of_le (nodes_le t),HonestImplementationCursor.empty] at h
  simpa only [read,beginAt,List.append_nil] using h

def blank : NodeRecord := ⟨[],[],[],0⟩

def extend : FirstTree → Tree
  | .leaf p y => .leaf p blank y []
  | .parent p n a => .parent p blank n fun i => extend (a i)

@[simp] theorem project (f : FirstTree) : FirstTree.ofTree (extend f) = f := by
  induction f with
  | leaf => rfl
  | parent p n v ih =>
    simp only [extend,FirstTree.ofTree,ih]

theorem pad_children {n : ℕ} (a : Fin n → FirstTree)
    (ih : ∀ i, treeEncode (extend (a i)) = List.replicate (treeEncode (extend (a i))).length false) :
    let w := encodeVector id fun i => treeEncode (extend (a i))
    w = List.replicate w.length false := by
  induction n with
  | zero => rfl
  | succ n loop =>
    simp only [encodeVector,id_eq,List.length_append,List.replicate_add]
    exact congrArg₂ List.append (ih 0) (loop (Fin.tail a) (fun i => ih i.succ))

theorem pad_blank (f : FirstTree) :
    treeEncode (extend f) = List.replicate (treeEncode (extend f)).length false := by
  induction f with
  | leaf => rfl
  | parent p n v ih =>
    simp only [extend,treeEncode,List.length_append,List.replicate_add]
    exact congrArg₂ List.append (show TreeOpeningCodec.record blank =
      List.replicate (TreeOpeningCodec.record blank).length false from rfl) (pad_children v ih)

theorem blank_len (p : NodeRecord) :
    (TreeOpeningCodec.record blank).length ≤ (TreeOpeningCodec.record p).length := by
  change 4 ≤ _
  simp only [TreeOpeningCodec.record,transcript_eq,record,pack_len,List.length_append,
    GraphWire.frame_length,unary,List.length_replicate,List.length_singleton]
  omega

theorem pad_len (f : FirstTree) :
    (treeEncode (extend f)).length ≤ (firstEncode f).length := by
  induction f with
  | leaf p y =>
    have := blank_len p
    simp only [extend,treeEncode,firstEncode,List.length_cons,List.length_append,GraphWire.frame_length,List.length_nil]
    omega
  | parent p a v ih =>
    simp only [extend,treeEncode,firstEncode,List.length_cons,List.length_append,
      GraphWire.encodeVector_length,id_eq]
    exact Nat.le_succ_of_le (Nat.add_le_add ((blank_len p).trans (Nat.le_add_right _ _))
      (Finset.sum_le_sum (fun i _ => ih i)))

def readFirst (w : Word) := read w (List.replicate w.length false)

theorem read_first (f : FirstTree) : readFirst (firstEncode f) = [extend f] := by
  have h := read_encode (extend f)
    (List.replicate ((firstEncode f).length - (treeEncode (extend f)).length) false)
  rw [project,pad_blank,← List.replicate_add,List.length_replicate,Nat.add_sub_of_le (pad_len f)] at h
  exact h

end OwfCommit.HonestImplementationForest
