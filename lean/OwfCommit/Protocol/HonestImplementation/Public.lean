import OwfCommit.Protocol.HonestImplementation.Read

/-! Recover the first and second chronological transcripts and all tree checks from the canonical public openings. -/
namespace OwfCommit.HonestImplementationPublic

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
open HonestImplementationWalk (Pair Token atOffset walk token)
open HonestImplementationParent (Stack)
open HonestImplementationAccount (zero)
open HonestImplementationExecute (Engine provided adapt charge charge_poly step_size)
open TreeOpeningCodec (firstDecode secondDecode)
open HonestImplementationInverse (first_iff second_iff)
open HonestImplementationForest (extend read_first read_encode)
open HonestImplementationView (packView)
open HonestImplementationRead (first_parse second_parse first_view tree_view)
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
  · simpa only [← FirstTree.ofTree_index,HonestImplementationForest.project] using idx
  · simpa only [HonestImplementationForest.project] using ok
  · apply C.output
    intro x
    simp only [low,high,original,NativeHonestTree.FirstTree.records,toWire,
      HonestImplementationForest.project,List.flatMap_append]
  · simpa only [HonestImplementationForest.project] using shape

theorem firstRoot (input : Fits r u) (N : Computes r u (digits n))
    (A : First r u H f) : Computes r u (fun x => List.ofFn (root (n x) (f x))) := by
  have J := plus input N (number input 1)
  exact (iteWord input (natEq input (len input A.index) J) A.index
    (uniformBits input J false)).output (fun _ => (root_eq ..).symm)

theorem images (input : Fits r u) {T : X → TwoPhaseTape}
    (B : Computes r u (fun x => expected (H x).image (T x))) (A : First r u H f) :
    Computes r u (fun x => [(T x).imagesMatch (H x).image (f x)]) :=
  (same input B A.images).output (fun _ => congrArg (fun b => [b])
    (HonestImplementationImages.matches_eq ..).symm)

theorem second (input : Fits r u) (E : Engine r u H)
    (W : Computes r u (fun x => firstEncode (FirstTree.ofTree (t x))))
    (V : Computes r u (fun x => treeEncode (t x))) :
    Computes r u (fun x => (t x).firstIndex) ∧ Computes r u (fun x => (t x).secondIndex) ∧
    History r u (fun x => later (t x)) ∧ Computes r u (fun x => [(t x).verify (H x)]) := by
  have D := tree_view input E W V
  exact ⟨D.index1,D.index2,D.later,D.checked⟩

end OwfCommit.HonestImplementationPublic
