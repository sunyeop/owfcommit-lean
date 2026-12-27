import OwfCommit.Protocol.HonestImplementation.Account
import OwfCommit.Protocol.HonestImplementation.Leaf

/-! Uniform aggregation of child packets. The source and internal histories are kept separate until the root. -/
namespace OwfCommit.HonestImplementationParent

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
open HonestImplementationAccount (low_parent high_parent later_parent outline_parent parent_cost)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a : X → ℕ} {u : X → Word} {H : X → Primitives}
    {p q : X → NodeRecord} {v : ∀ x, Fin (a x) → Tree}

theorem parent (input : Fits r u) (O : Ops r u H) (P : Node r u p) (Q : Node r u q)
    (N : Computes r u (digits a))
    (V : Has (source a r) (extended a u) (fun i => H i.1) (fun i => v i.1 i.2)) :
    Has r u H (fun x => Tree.parent (p x) (q x) (a x) (v x)) := by
  have D := HonestImplementationView.parts (room input N) V
  obtain ⟨T,J,_⟩ := HonestImplementationNode.parts input P
  obtain ⟨S,K,_⟩ := HonestImplementationNode.parts input Q
  have B := WordAlgorithmGather.words input N
    (w := fun x i => firstEncode (FirstTree.ofTree (v x i))) D.first
  have C := WordAlgorithmGather.words input N (w := fun x i => treeEncode (v x i)) D.second
  have E := WordAlgorithmGather.words input N
    (w := fun x i => outline (FirstTree.ofTree (v x i))) D.shape
  have F := WordAlgorithmGather.words input N (w := fun x i => (v x i).firstIndex) D.index1
  have G := WordAlgorithmGather.words input N (w := fun x i => (v x i).secondIndex) D.index2
  have L := histories input N (t := fun x i => low (v x i)) D.sources
  have M := histories input N (t := fun x i => high (v x i)) D.parents
  have R := histories input N (t := fun x i => later (v x i)) D.later
  have Y := every input N (b := fun x i => (FirstTree.ofTree (v x i)).verify (H x)) D.ok
  have Z := every input N (b := fun x i => (v x i).verify (H x)) D.checked
  have A1 := HonestImplementationNode.label input O P F
  have A2 := HonestImplementationNode.label input O Q G
  have Q1 := HonestImplementationStampCode.observedCode input P F
  have Q2 := HonestImplementationStampCode.observedCode input Q G
  have B1 := WordAlgorithmGather.words input N
    (w := fun x i => HonestImplementationView.firstMark (v x i)) D.mark1
  have B2 := WordAlgorithmGather.words input N
    (w := fun x i => HonestImplementationView.secondMark (v x i)) D.mark2
  have U := HonestImplementationNode.count input N
  have tag := literal input [true]
  apply HonestImplementationView.packView input
  refine ⟨?_,?_,J,K,?_,?_,?_,?_,?_,both input (both input A1 A2) Z,?_,?_⟩
  · apply (cat input tag (cat input (cat input P U) B)).output
    intro x
    rw [FirstTree.ofTree,firstEncode,WordAlgorithmGather.vector]
    rfl
  · apply (cat input Q C).output
    intro x
    rw [treeEncode,WordAlgorithmGather.vector]
  · exact L.output (fun _ => congrArg record (low_parent ..).symm)
  · exact (concat input M (expand_wire input T)).output (fun _ => congrArg record (high_parent ..).symm)
  · exact (concat input R (expand_wire input S)).output (fun _ => congrArg record (later_parent ..).symm)
  · exact (cat input tag (cat input (cat input (literal input (TreeOpeningCodec.record blank)) U) E)).output
      (fun _ => (outline_parent ..).symm)
  · apply (both input A1 Y).output
    intro x
    simp only [FirstTree.ofTree,FirstTree.verify,FirstTree.ofTree_index,gather]
  · exact (cat input tag (cat input (cat input Q1 U) B1)).output
      (fun _ => (HonestImplementationAccount.first_mark ..).symm)
  · exact (cat input tag (cat input (cat input Q2 U) B2)).output
      (fun _ => (HonestImplementationAccount.second_mark ..).symm)

theorem empty (input : Fits r u) (O : Ops r u H) (P : Node r u p) (Q : Node r u q) :
    Has r u H (fun x => HonestImplementationAccount.zero (p x) (q x)) := by
  have N := number input 0
  apply parent (a := fun _ => 0) (v := fun _ => Fin.elim0) input O P Q N
  exact (literal (room input N) []).output fun i => Fin.elim0 i.2

abbrev Stack (r : X → ℕ) (u : X → Word) (H : X → Primitives) (l : X → List Tree) :=
  Data r u (fun x => packet (H x)) l

theorem pop {l : X → List Tree} (input : Fits r u) (O : Ops r u H) (P : Node r u p) (Q : Node r u q)
    (N : Computes r u (digits a)) (L : Stack r u H l) (ok : ∀ x, a x ≤ (l x).length) :
    Stack r u H (fun x => Tree.parent (p x) (q x) (a x) (sub (l x) (a x) (ok x)) :: (l x).drop (a x)) := by
  have h := room input N
  let b := fun i : Range a => i.1
  have U : Stack (source a r) (extended a u) (fun i => H i.1) (fun i => l i.1) :=
    (WordAlgorithmPair.tail h).seq (L.restrict b)
  have J := WordAlgorithmSequence.get (i := fun i => Fin.castLE (ok i.1) i.2) h U
    (GateArithmeticTable.index input N)
  have A := parent (v := fun x => sub (l x) (a x) (ok x)) input O P Q N J
  exact WordAlgorithmSequence.push input (WordAlgorithmSequence.tail input L N) A

theorem eq_node (p q : NodeRecord) (l : List Tree) {m k : ℕ} (h : m ≤ l.length) (g : k ≤ l.length)
    (e : m = k) : Tree.parent p q m (sub l m h) = Tree.parent p q k (sub l k g) := by
  subst k
  rfl

theorem combine {l : X → List Tree} (input : Fits r u) (O : Ops r u H)
    (P : Node r u p) (Q : Node r u q) (N : Computes r u (digits a)) (L : Stack r u H l) :
    Stack r u H (fun x => merge (p x) (q x) (a x) (l x)) := by
  have M := WordAlgorithmSequence.count input L
  have K := minus input N (minus input N M)
  have Y := pop input O P Q K L (by intro x; omega)
  apply (iteWord input (natLt input M N) L Y).output
  intro x
  dsimp only
  by_cases e : (l x).length < a x
  · rw [ite_eq_left e,merge,dite_eq_right (Nat.not_le_of_gt e)]
  · have ok := Nat.le_of_not_gt e
    simp only [ite_eq_right e,merge,dite_eq_left ok,Nat.sub_eq_zero_of_le ok,Nat.sub_zero]
    apply congrArg (serial _)
    exact congrArg (· :: _) (eq_node _ _ _ _ _ (by omega))

end OwfCommit.HonestImplementationParent
