import OwfCommit.Protocol.HonestImplementation.Parse
import OwfCommit.Protocol.HonestImplementation.Inverse

/-! Exact executable decoding of the first and paired openings. A canonical re-encoding check removes guesses on malformed inputs. -/
namespace OwfCommit.HonestImplementationRead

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def top (l : List Tree) : Tree := l.headD (.leaf blank blank [] [])
def one (w : Word) := top (HonestImplementationForest.readFirst w)
def first (w : Word) := FirstTree.ofTree (one w)
def pairTree (w v : Word) := top (HonestImplementationForest.read w v)

theorem one_exact (f : FirstTree) : one (firstEncode f) = extend f := by
  rw [one,read_first]
  rfl

theorem first_exact (f : FirstTree) : first (firstEncode f) = f := by
  rw [first,one_exact,HonestImplementationForest.project]

theorem paired_exact (t : Tree) :
    pairTree (firstEncode (FirstTree.ofTree t)) (treeEncode t) = t := by
  have h := read_encode t []
  rw [List.append_nil] at h
  rw [pairTree,h]
  rfl

theorem decode_one (w : Word) :
    firstDecode w = if firstEncode (first w) = w then some (first w) else none := by
  split
  · rename_i h
    exact first_iff.mpr h.symm
  · rename_i no
    cases h : firstDecode w with
    | none => rfl
    | some f =>
      rw [first_iff.mp h,first_exact] at no
      contradiction

def valid (w v : Word) :=
  (firstEncode (FirstTree.ofTree (pairTree w v)) == w) && (treeEncode (pairTree w v) == v)

theorem decode_pair (f : FirstTree) (v : Word) :
    secondDecode f v = if valid (firstEncode f) v then some (pairTree (firstEncode f) v) else none := by
  split
  · rename_i h
    rw [valid,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
    have e := congrArg firstDecode h.1
    simp only [TreeOpeningCodec.firstDecode_encode,Option.some.injEq] at e
    exact second_iff.mpr ⟨e,h.2.symm⟩
  · rename_i no
    cases h : secondDecode f v with
    | none => rfl
    | some t =>
      obtain ⟨rfl,rfl⟩ := second_iff.mp h
      simp [valid,paired_exact] at no

variable {X : Type} {r : X → ℕ} {u v w : X → Word} {H : X → Primitives}
    {l : X → List Tree} {f : X → FirstTree} {t : X → Tree}

theorem getTop (input : Fits r u) (E : Engine r u H) (L : Stack r u H l) :
    Has r u H (fun x => top (l x)) := by
  have B : Node r u (fun _ => blank) := literal input (TreeOpeningCodec.record blank)
  have A := HonestImplementationLeaf.leaf input (provided input E) B B (literal input []) (literal input [])
  have J := WordAlgorithmSequence.count input L
  have D := WordAlgorithmSequence.data input L
  apply (selectWord input J (field input D (number input 0)) A).output
  intro x
  dsimp only
  cases l x with
  | nil => rfl
  | cons a s =>
    rw [WordAlgorithmSequence.chunk_cons,WordAlgorithmScan.skip_zero,WordAlgorithmScan.left]
    rfl

theorem first_parse (input : Fits r u) (E : Engine r u H) (W : Computes r u w) :
    View r u H (fun x => one (w x)) ∧
      Computes r u (fun x => [(firstDecode (w x)).isSome]) := by
  have V := HonestImplementationView.parts input (getTop input E (HonestImplementationParse.firstStream input E W))
  refine ⟨V,?_⟩
  have test := words input V.first W
  apply test.output
  intro x
  change [decide (firstEncode (first (w x)) = w x)] = _
  rw [decode_one]
  split
  · rename_i h
    rw [decide_eq_true h]
    rfl
  · rename_i h
    rw [decide_eq_false h]
    rfl

theorem second_parse (input : Fits r u) (E : Engine r u H)
    (W : Computes r u (fun x => firstEncode (f x))) (V : Computes r u v) :
    View r u H (fun x => pairTree (firstEncode (f x)) (v x)) ∧
      Computes r u (fun x => [(secondDecode (f x) (v x)).isSome]) := by
  have D := HonestImplementationView.parts input (getTop input E (HonestImplementationParse.bothStreams input E W V))
  refine ⟨D,?_⟩
  apply (both input (same input D.first W) (same input D.second V)).output
  intro x
  change [valid (firstEncode (f x)) (v x)] = _
  rw [decode_pair]
  cases valid (firstEncode (f x)) (v x) <;> rfl

theorem first_view (input : Fits r u) (E : Engine r u H)
    (W : Computes r u (fun x => firstEncode (f x))) : View r u H (fun x => extend (f x)) := by
  have D := (first_parse input E W).1
  simpa only [one_exact] using D

theorem tree_view (input : Fits r u) (E : Engine r u H)
    (W : Computes r u (fun x => firstEncode (FirstTree.ofTree (t x))))
    (V : Computes r u (fun x => treeEncode (t x))) : View r u H t := by
  have D := (second_parse input E W V).1
  simpa only [paired_exact] using D

end OwfCommit.HonestImplementationRead
