import OwfCommit.Protocol.HonestImplementation.StampCode

/-! What a checked subtree exports. The paired openings, both shape checks, roots and chronological wires are retained. -/
namespace OwfCommit.HonestImplementationView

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def toWire (v : List NodeRecord) : Transcript := v.flatMap fun p => expand p.transcript
def low (t : Tree) := toWire (NativeHonestTree.FirstTree.sources (FirstTree.ofTree t))
def high (t : Tree) := toWire (NativeHonestTree.FirstTree.parents (FirstTree.ofTree t))
def later (t : Tree) := toWire (secondRecords t)

def firstMark (t : Tree) := firstEncode (HonestImplementationStamp.first (FirstTree.ofTree t))
def secondMark (t : Tree) := firstEncode (HonestImplementationStamp.second t)

def packet (H : Primitives) (t : Tree) : Word :=
  joinWords (firstEncode (FirstTree.ofTree t)) (
  joinWords (treeEncode t) (
  joinWords (t.firstIndex) (
  joinWords (t.secondIndex) (
  joinWords (record (low t)) (
  joinWords (record (high t)) (
  joinWords (record (later t)) (
  joinWords (outline (FirstTree.ofTree t)) (
  joinWords ([(FirstTree.ofTree t).verify H]) (
  joinWords ([t.verify H]) (
  joinWords (firstMark t) (
  joinWords (secondMark t) ([]))))))))))))

abbrev Has {X : Type} (r : X → ℕ) (u : X → Word) (H : X → Primitives) (t : X → Tree) :=
  Computes r u (fun x => packet (H x) (t x))

variable {X : Type} {r : X → ℕ} {u : X → Word} {H : X → Primitives} {t : X → Tree}

structure View (r : X → ℕ) (u : X → Word) (H : X → Primitives) (t : X → Tree) : Prop where
  first : Computes r u (fun x => firstEncode (FirstTree.ofTree (t x)))
  second : Computes r u (fun x => treeEncode (t x))
  index1 : Computes r u (fun x => (t x).firstIndex)
  index2 : Computes r u (fun x => (t x).secondIndex)
  sources : Computes r u (fun x => record (low (t x)))
  parents : Computes r u (fun x => record (high (t x)))
  later : Computes r u (fun x => record (later (t x)))
  shape : Computes r u (fun x => outline (FirstTree.ofTree (t x)))
  ok : Computes r u (fun x => [(FirstTree.ofTree (t x)).verify (H x)])
  checked : Computes r u (fun x => [(t x).verify (H x)])
  mark1 : Computes r u (fun x => firstMark (t x))
  mark2 : Computes r u (fun x => secondMark (t x))

theorem packView (input : Fits r u) (V : View r u H t) : Has r u H t :=
  join input V.first (
  join input V.second (
  join input V.index1 (
  join input V.index2 (
  join input V.sources (
  join input V.parents (
  join input V.later (
  join input V.shape (
  join input V.ok (
  join input V.checked (
  join input V.mark1 (
  join input V.mark2 (literal input []))))))))))))

theorem getParts {a b : X → Word} (input : Fits r u)
    (A : Computes r u (fun x => joinWords (a x) (b x))) :
    Computes r u a ∧ Computes r u b := by
  obtain ⟨P,Q⟩ := WordAlgorithmSlice.split (u := a) (v := b) (fits_of_computes A input)
  exact ⟨A.seq P,A.seq Q⟩

theorem parts (input : Fits r u) (A : Has r u H t) : View r u H t := by
  unfold Has packet at A
  obtain ⟨P0,A⟩ := getParts input A
  obtain ⟨P1,A⟩ := getParts input A
  obtain ⟨P2,A⟩ := getParts input A
  obtain ⟨P3,A⟩ := getParts input A
  obtain ⟨P4,A⟩ := getParts input A
  obtain ⟨P5,A⟩ := getParts input A
  obtain ⟨P6,A⟩ := getParts input A
  obtain ⟨P7,A⟩ := getParts input A
  obtain ⟨P8,A⟩ := getParts input A
  obtain ⟨P9,A⟩ := getParts input A
  obtain ⟨P10,A⟩ := getParts input A
  obtain ⟨P11,_⟩ := getParts input A
  exact ⟨P0,P1,P2,P3,P4,P5,P6,P7,P8,P9,P10,P11⟩

theorem weight (H : Primitives) (t : Tree) :
    WordAlgorithmSequence.cost (packet H) t =
      4*( (firstEncode (FirstTree.ofTree t)).length + (treeEncode t).length +
        t.firstIndex.length + t.secondIndex.length + (record (low t)).length +
        (record (high t)).length + (record (later t)).length +
        (outline (FirstTree.ofTree t)).length + (firstMark t).length + (secondMark t).length ) + 34 := by
  simp only [WordAlgorithmSequence.cost,packet,joinedLen,List.length_singleton,List.length_nil]
  omega

end OwfCommit.HonestImplementationView
