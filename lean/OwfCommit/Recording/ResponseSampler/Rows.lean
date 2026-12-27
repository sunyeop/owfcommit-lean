import OwfCommit.Recording.ResponseSampler.Option
import OwfCommit.Recording.HeavySources.SourceContinuation
import OwfCommit.Protocol.HonestImplementation.Walk
import OwfCommit.Machines.WordAlgorithms.Gather

/-! Read the first index and second preimage of every source in a pair of tree encodings. -/
namespace OwfCommit.ResponseSamplerRows

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (bytes)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open TwoPhaseCommitment InteractiveHashing HonestOpening
open WordAlgorithmFrame (value)
open WordAlgorithmTrace (record)
open WordAlgorithmHistory (History)
open WordAlgorithmGather (gather)
open HonestImplementationPrefix
open NativeHonestTree
open WordAlgorithmFrame
open HonestImplementationCursor (Cursor code left right ltail rtail tag advance beginAt forest)
open HonestImplementationForest (nodes nodes_le)
open HonestImplementationWalk (atOffset Pair walk token)
open TreeOpeningCodec (firstEncode treeEncode)
open GraphWire (encodeVector)
open NativeTape.Reader
open HeavySourceContinuation (SourceReading readings)

def pair (a : SourceReading) : Word × Word := (a.first.index,a.preimage)

def rows : HonestOpening.Tree → Transcript
  | .leaf p _ _ x => [(p.index,x)]
  | .parent _ _ _ v => gather fun i => rows (v i)

theorem shaped (s : Shape) (t : HonestOpening.Tree) (valid : s.validFirst (FirstTree.ofTree t) = true) :
    (readings s t).map pair = rows t := by
  induction s generalizing t with
  | source i p q => cases t with
    | leaf => rfl
    | parent => cases valid
  | parent i p q m c ih => cases t with
    | leaf => cases valid
    | parent a b k v =>
      have fit : m = k := by by_contra h; simp [FirstTree.ofTree,Shape.validFirst,h] at valid
      subst k
      simp [FirstTree.ofTree,Shape.validFirst] at valid
      simp [readings,rows,gather,List.map_flatten,List.map_ofFn,Function.comp_def,
        fun i => ih i (v i) (valid.2 i)]

def nextRow (c : Cursor) : Transcript :=
  if c.1 = [] then [] else if tag c then [] else [((node (left c)).index,value (rtail c))]

def scan : ℕ → Cursor → Transcript
  | 0,_ => []
  | n+1,c => nextRow c ++ scan n (advance c)

theorem scan_leaf (p q : NodeRecord) (y x : Word) (c : Cursor) (n : ℕ) :
    scan (n+1) (beginAt (.leaf p q y x) c) = (p.index,x) :: scan n c := by
  simp only [scan,nextRow,beginAt,FirstTree.ofTree,firstEncode,treeEncode,List.cons_append,
    List.append_assoc,advance,tag,List.headD_cons,left,right,ltail,rtail,List.drop_succ_cons,
    List.drop_zero,(node_append ..).1,(node_append ..).2,WordAlgorithmScan.left,
    WordAlgorithmScan.right]
  rfl

theorem scan_parent (p q : NodeRecord) {a : ℕ} (v : Fin a → HonestOpening.Tree) (c : Cursor) (n : ℕ) :
    scan (n+1) (beginAt (.parent p q a v) c) = scan n (forest v c) := by
  simp only [scan,nextRow,beginAt,FirstTree.ofTree,firstEncode,treeEncode,List.cons_append,
    List.append_assoc,advance,tag,List.headD_cons,ltail,rtail,left,right,List.drop_succ_cons,
    List.drop_zero,(node_append ..).1,(node_append ..).2,trim_prefix]
  rfl

theorem children {a : ℕ} (v : Fin a → HonestOpening.Tree)
    (ih : ∀ i (c : Cursor) (m : ℕ),
      scan (nodes (v i)+m) (beginAt (v i) c) = rows (v i) ++ scan m c)
    (c : Cursor) (m : ℕ) :
    scan ((∑ i, nodes (v i))+m) (forest v c) =
      gather (fun i => rows (v i)) ++ scan m c := by
  induction a with
  | zero => simp [forest,encodeVector,gather]
  | succ a loop =>
    rw [HonestImplementationCursor.forest_cons,Fin.sum_univ_succ,Nat.add_assoc,ih,
      gather,List.ofFn_succ,List.flatten_cons,List.append_assoc]
    exact congrArg (rows (v 0) ++ ·) (loop (Fin.tail v) (fun i => ih i.succ))

theorem scan_rows (t : HonestOpening.Tree) (c : Cursor) (m : ℕ) :
    scan (nodes t + m) (beginAt t c) = rows t ++ scan m c := by
  induction t generalizing c m with
  | leaf p q y x =>
    rw [nodes,Nat.add_comm,scan_leaf,rows,List.singleton_append]
  | parent p q a v ih =>
    rw [nodes,Nat.succ_add,scan_parent,children v ih,rows]

theorem exhausted (n : ℕ) (c : Cursor) (e : c.1 = []) : scan n c = [] := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h : (advance c).1 = [] := List.eq_nil_of_length_eq_zero
      (Nat.eq_zero_of_le_zero ((HonestImplementationCursor.shorter c).1.trans (by simp [e])))
    rw [scan,ih _ h,nextRow,ite_eq_left e,List.append_nil]

theorem parsed (t : HonestOpening.Tree) : scan (firstEncode (FirstTree.ofTree t)).length
    (firstEncode (FirstTree.ofTree t),treeEncode t) = rows t := by
  let w := firstEncode (FirstTree.ofTree t)
  have h := scan_rows t ([],[]) (w.length-nodes t)
  rw [Nat.add_sub_of_le (nodes_le t),exhausted _ ([],[]) rfl] at h
  simpa only [beginAt,List.append_nil] using h

theorem gather_scan (c : Cursor) (n : ℕ) :
    scan n c = gather fun i : Fin n => nextRow (atOffset c i.val) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [scan,ih,gather,gather,List.ofFn_succ,List.flatten_cons]
    rfl

variable {X : Type} {r n : X → ℕ} {u : X → Word} {c : X → Cursor} {t : X → HonestOpening.Tree}

theorem next (input : Fits r u) (V : Pair r u c) :
    History r u (fun x => nextRow (c x)) := by
  have T := token input V
  have Z := WordAlgorithmHistory.empty input
  have Y := WordAlgorithmHistory.singleton input (HonestImplementationNode.parts input T.fstNode).2.1 T.x
  apply (WordAlgorithmPredicate.iteWord input
    (WordAlgorithmEqual.words input T.first (literal input [])) Z (byBit input T.kind Z Y)).output
  intro x
  dsimp only [nextRow]
  split_ifs <;> rfl

theorem uniform (input : Fits r u) (A : Computes r u (fun x => firstEncode (FirstTree.ofTree (t x))))
    (B : Computes r u (fun x => treeEncode (t x))) :
    History r u (fun x => rows (t x)) := by
  let c := fun x => (firstEncode (FirstTree.ofTree (t x)),treeEncode (t x))
  let n := fun x => (c x).1.length
  have V : Pair r u c := WordAlgorithmSlice.join input A B
  have N : Computes r u (digits n) := len input A
  have fit := room input N
  let p := fun i : Range n => i.1
  have R := (WordAlgorithmPair.tail fit).seq (V.restrict p)
  have G := next fit (walk (c := fun i => c (p i)) fit R (GateArithmeticTable.index input N))
  apply (WordAlgorithmGather.histories input N
    (t := fun x i => nextRow (atOffset (c x) i.val)) G).output
  intro x
  dsimp only
  rw [← gather_scan]
  exact congrArg record (parsed _)

end
end OwfCommit.ResponseSamplerRows
