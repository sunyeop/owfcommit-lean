import V19HonestProofRead

/-! Recover the first and second chronological transcripts and all tree checks from the canonical public openings. -/
namespace OwfCommit.V19HonestProofPublic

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
open V19HonestProofAccount (low_parent high_parent later_parent outline_parent parent_cost)
open V19HonestProofWalk (Pair Token atOffset walk token)
open V19HonestProofParent (Stack)
open V19HonestProofAccount (zero)
open V19HonestProofExecute (Engine provided adapt charge charge_poly step_size)
open TreeOpeningCodec (firstDecode secondDecode)
open V19HonestProofInverse (first_iff second_iff)
open V19HonestProofForest (extend read_first read_encode)
open V19HonestProofView (packView)
open V19HonestProofRead (first_parse second_parse first_view tree_view)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def original (f : FirstTree) := toWire (NativeHonestTree.FirstTree.records f)

def root (n : ℕ) (f : FirstTree) := (decodeBits (n+1) f.index).getD (fun _ => false)

theorem root_eq (n : ℕ) (f : FirstTree) :
    List.ofFn (root n f) = if f.index.length = n+1 then f.index else List.replicate (n+1) false := by
  rw [root,decodeBits]
  split
  · rename_i e
    exact of_sized _ e
  · exact List.ofFn_const _ _

variable {X : Type} {r n : X → ℕ} {u : X → Word} {H : X → Primitives}
    {f : X → FirstTree} {t : X → Tree}

structure First (r : X → ℕ) (u : X → Word) (H : X → Primitives) (f : X → FirstTree) : Prop where
  index : Computes r u (fun x => (f x).index)
  check : Computes r u (fun x => [(f x).verify (H x)])
  wire : History r u (fun x => original (f x))
  images : Computes r u (fun x => outline (f x))

theorem first (input : Fits r u) (E : Engine r u H)
    (W : Computes r u (fun x => firstEncode (f x))) : First r u H f := by
  have D := first_view input E W
  have idx := D.index1
  have ok := D.ok
  have shape := D.shape
  have C := concat input (s := fun x => high (extend (f x))) (t := fun x => low (extend (f x)))
    D.sources D.parents
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [← FirstTree.ofTree_index,V19HonestProofForest.project] using idx
  · simpa only [V19HonestProofForest.project] using ok
  · apply C.output
    intro x
    simp only [low,high,original,NativeHonestTree.FirstTree.records,toWire,
      V19HonestProofForest.project,List.flatMap_append]
  · simpa only [V19HonestProofForest.project] using shape

theorem firstRoot (input : Fits r u) (N : Computes r u (digits n))
    (A : First r u H f) : Computes r u (fun x => List.ofFn (root (n x) (f x))) := by
  have J := plus input N (number input 1)
  exact (iteWord input (natEq input (len input A.index) J) A.index
    (uniformBits input J false)).output (fun _ => (root_eq ..).symm)

theorem images (input : Fits r u) {T : X → TwoPhaseTape}
    (B : Computes r u (fun x => expected (H x).image (T x))) (A : First r u H f) :
    Computes r u (fun x => [(T x).imagesMatch (H x).image (f x)]) :=
  (same input B A.images).output (fun _ => congrArg (fun b => [b])
    (V19HonestProofImages.matches_eq ..).symm)

theorem second (input : Fits r u) (E : Engine r u H)
    (W : Computes r u (fun x => firstEncode (FirstTree.ofTree (t x))))
    (V : Computes r u (fun x => treeEncode (t x))) :
    Computes r u (fun x => (t x).firstIndex) ∧ Computes r u (fun x => (t x).secondIndex) ∧
    History r u (fun x => later (t x)) ∧ Computes r u (fun x => [(t x).verify (H x)]) := by
  have D := tree_view input E W V
  exact ⟨D.index1,D.index2,D.later,D.checked⟩

end OwfCommit.V19HonestProofPublic
