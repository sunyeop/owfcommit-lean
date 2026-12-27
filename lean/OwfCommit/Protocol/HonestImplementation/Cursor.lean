import OwfCommit.Protocol.HonestImplementation.Node

/-! Read one preorder token from two synchronized opening streams. The first stream specifies both shapes. -/
namespace OwfCommit.HonestImplementationCursor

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Cursor := Word × Word
def code (c : Cursor) := joinWords c.1 c.2
def tag (c : Cursor) := c.1.headD false
def left (c : Cursor) := c.1.drop 1
def right (c : Cursor) := c.2
def ltail (c : Cursor) := pastNode (left c)
def rtail (c : Cursor) := pastNode (right c)
def arity (c : Cursor) := leading (ltail c)

def advance (c : Cursor) : Cursor :=
  if tag c then (trim (ltail c),rtail c)
  else (WordAlgorithmFrame.rest (ltail c),WordAlgorithmFrame.rest (rtail c))

theorem shorter (c : Cursor) :
    (advance c).1.length ≤ c.1.length ∧ (advance c).2.length ≤ c.2.length := by
  have l : (ltail c).length ≤ c.1.length := (past_size _).trans (by simp [left])
  have r : (rtail c).length ≤ c.2.length := past_size _
  unfold advance
  split
  · exact ⟨(trim_size _).trans l,r⟩
  · exact ⟨(rest_size _).trans l,(rest_size _).trans r⟩

def sub {α : Type} (l : List α) (k : ℕ) (h : k ≤ l.length) (i : Fin k) :=
  l.get (Fin.castLE h i)

theorem first_part {α : Type} (l : List α) (k : ℕ) (h : k ≤ l.length) :
    List.ofFn (sub l k h) = l.take k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i a b
    simp [sub]

theorem sub_append {α : Type} {n : ℕ} (a : Fin n → α) (l : List α)
    (h : n ≤ (List.ofFn a ++ l).length) : sub (List.ofFn a ++ l) n h = a := by
  apply List.ofFn_injective
  rw [first_part,List.take_left' List.length_ofFn]

def merge (p q : NodeRecord) (k : ℕ) (l : List Tree) : List Tree :=
  if h : k ≤ l.length then Tree.parent p q k (sub l k h) :: l.drop k else l

theorem merge_append (p q : NodeRecord) {n : ℕ} (a : Fin n → Tree) (l : List Tree) :
    merge p q n (List.ofFn a ++ l) = Tree.parent p q n a :: l := by
  rw [merge,dite_eq_left (by simp),sub_append,List.drop_left' List.length_ofFn]

def execute (c : Cursor) (l : List Tree) : List Tree :=
  if c.1 = [] then l
  else if tag c then merge (node (left c)) (node (right c)) (arity c) l
  else .leaf (node (left c)) (node (right c)) (value (ltail c)) (value (rtail c)) :: l

def run : ℕ → Cursor → List Tree
  | 0,_ => []
  | n+1,c => execute c (run n (advance c))

theorem empty (s : Word) (n : ℕ) : run n ([],s) = [] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run,execute,ite_eq_left rfl]
    exact ih _

def beginAt (t : Tree) (c : Cursor) : Cursor :=
  (firstEncode (FirstTree.ofTree t) ++ c.1, treeEncode t ++ c.2)

theorem run_leaf (p q : NodeRecord) (y x : Word) (c : Cursor) (n : ℕ) :
    run (n+1) (beginAt (.leaf p q y x) c) = .leaf p q y x :: run n c := by
  simp only [run,execute,beginAt,FirstTree.ofTree,firstEncode,treeEncode,List.cons_append,
    List.append_assoc,advance,tag,List.headD_cons,left,right,ltail,rtail,List.drop_succ_cons,
    List.drop_zero,(node_append ..).1,(node_append ..).2,WordAlgorithmScan.left,
    WordAlgorithmScan.right]
  rfl

def forest {a : ℕ} (v : Fin a → Tree) (c : Cursor) : Cursor :=
  (encodeVector id (fun i => firstEncode (FirstTree.ofTree (v i))) ++ c.1,
    encodeVector id (fun i => treeEncode (v i)) ++ c.2)

theorem run_parent (p q : NodeRecord) {a : ℕ} (v : Fin a → Tree) (c : Cursor) (n : ℕ) :
    run (n+1) (beginAt (.parent p q a v) c) = merge p q a (run n (forest v c)) := by
  simp only [run,execute,beginAt,FirstTree.ofTree,firstEncode,treeEncode,List.cons_append,
    List.append_assoc,advance,tag,List.headD_cons,arity,ltail,rtail,left,right,List.drop_succ_cons,
    List.drop_zero,(node_append ..).1,(node_append ..).2,leading_prefix,trim_prefix]
  rfl

theorem forest_cons {a : ℕ} (v : Fin (a+1) → Tree) (c : Cursor) :
    forest v c = beginAt (v 0) (forest (Fin.tail v) c) := by
  simp only [forest,beginAt,encodeVector,List.append_assoc]
  rfl

end OwfCommit.HonestImplementationCursor
