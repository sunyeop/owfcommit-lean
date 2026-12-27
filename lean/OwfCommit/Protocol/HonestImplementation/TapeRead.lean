import OwfCommit.Protocol.HonestImplementation.TreeBits
import OwfCommit.Protocol.HonestImplementation.TileGrid

/-! One uniform program reads every seed, padded source and both fallback blocks. -/
namespace OwfCommit.HonestImplementationTapeRead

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
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open WordAlgorithmSequence (Data serial chunk total)
open WordAlgorithmGather (gather)
open HonestImplementationCases (Bit Some byTest casesOf defaultCase flag yes no)
open WordAlgorithmList (collect prefixPart concatenate)
open WordAlgorithmScan (project)
open WordAlgorithmFind (tag Found present recover search)
open HonestImplementationNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open HonestImplementationSpec (Spec)
open HonestImplementationRules (challenges)
open NativeHonestTree (Input)
open HonestImplementationJob (task arg done spec Task unpack)
open HonestImplementationCompress (compress)
open HonestImplementationProgress (report)
open WordAlgorithmMapM (tag_drop)
open NativeHonestTree (Shape TwoPhaseTape NodeTape subtreeSize)
open NativeTape (Reader)
open WordAlgorithmSequence (cost total serial_size total_append)
open HonestImplementationJob (specCode readSpec)
open HonestImplementationTraverse (Traversal)
open HonestImplementationSplit (left_eq right_eq prefix_eq)
open HonestImplementationSpec (pick row)
open WordAlgorithmGather (measure)
open HonestImplementationTiles (Tile top list place shift rangeIds rootTile)
open WordAlgorithmData (many vector)
open HonestImplementationSweep (level)
open HonestImplementationTileCode (code placeCode)
open WordAlgorithmSequence (total_cons total_ofFn)
open HonestImplementationCompute (bound7)
open NativeTape.Reader (shapeOf)
open HonestImplementationTiles (place_map gather_map)
open WordAlgorithmSegments (span span_append segments segments_append)
open WordAlgorithmSequence (chunk_append chunk_cons)
open ThresholdParameters (inputWidth pad)
open HonestImplementationAtoms (Atom flatten leaf encode)
open IndexedHashCircuitValid (parts)
open HonestImplementationConsume (Good valueSize segment)
open HonestImplementationTiles (place)
open NativeTape.Reader (tree bits seed tree_shape)
open HonestImplementationTreeBits (sourceCode correct)
open WordAlgorithmSegments (Widths)
open HonestImplementationTileGrid (Layouts)
open NativeTape.Reader (program sender)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n m k : X → ℕ} {u w : X → Word} {F : X → Shape} {a : X → Tile}

theorem seedSize {p : X → NodeSpec} (input : Fits r u) (S : Spec r u p) :
    Computes r u (digits fun x => (p x).seedWidth) :=
  minus input (times input (number input 7) S.input) S.hash

theorem count (input : Fits r u) (N : Computes r u (digits n)) (B : Bit r u (fun x => (a x).leaf)) :
    Computes r u (digits fun x => valueSize (n x) (a x)) := by
  apply (byBit input B N (number input 0)).output
  intro x
  by_cases h : (a x).leaf <;> simp [valueSize,digits,h]

theorem widths (N : Computes r u (digits n)) :
    Widths r u (fun _ => code) (fun x => HonestImplementationConsume.size (n x)) := by
  constructor
  intro Y p v z h U E
  have D := HonestImplementationTileCode.read (v := z) h E
  exact plus h (count (a := z) h (U.seq (N.restrict p)) D.leaf)
    (plus h (seedSize h D.first) (seedSize h D.second))

theorem one (input : Fits r u) (N : Computes r u (digits n)) (M : Computes r u (digits m))
    (A : Computes r u (fun x => code (a x))) (W : Computes r u w) :
    Computes r u (fun x => HonestImplementationConsume.segment (n x) (m x) (a x) (w x)) := by
  have D := HonestImplementationTileCode.read (v := a) input A
  have P := cat input (take input W N) (uniformBits input (minus input M N) false)
  have X0 := byBit input D.leaf P (literal input [])
  have T := drop input W (count (a := a) input N D.leaf)
  have I := seedSize input D.first
  exact wrap input (cat input (wrap input A) (cat input (wrap input X0)
    (cat input (wrap input (take input T I)) (drop input T I))))

abbrev Post (r : X → ℕ) (u : X → Word) (T : X → TwoPhaseTape) :=
  Data r u (fun _ => encode) (fun x => flatten true (T x))

theorem read (input : Fits r u) (N : Computes r u (digits n)) (M : Computes r u (digits m))
    (L : Data r u (fun _ => code) (fun x => list true (F x)))
    {s : ∀ x, Bits (tree (sourceCode (n x) (m x)) (F x)).width}
    (S : Computes r u (fun x => List.ofFn (s x))) :
    Post r u (fun x => (tree (sourceCode (n x) (m x)) (F x)).read (s x)) := by
  have A : Computes r u (fun x => segments (HonestImplementationConsume.size (n x))
      (HonestImplementationConsume.segment (n x) (m x)) (list true (F x)) (List.ofFn (s x))) := by
    apply WordAlgorithmSegments.read (g := fun x => HonestImplementationConsume.segment (n x) (m x))
      input L (widths N) S
    intro Y p v b z h U E B
    exact one (a := z) h (U.seq (N.restrict p)) (U.seq (M.restrict p)) E B
  refine WordAlgorithmPair.mk input (numEq (WordAlgorithmSequence.count input L) ?_) (A.output ?_)
  · intro x
    have e := HonestImplementationAtoms.tiles true ((tree (sourceCode (n x) (m x)) (F x)).read (s x))
    rw [tree_shape] at e
    exact (congrArg List.length e.symm).trans (List.length_map _)
  · intro x
    simpa only [List.append_nil] using (correct _ _ _).output (s x) []

theorem senderWidth (m : X → ℕ) (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (D : Layouts r u F) :
    Computes r u (digits fun x => (sender (sourceCode (n x) (m x)) (F x) (k x)).width) := by
  have T := WordAlgorithmSegments.count input (D true) (widths N)
  have W := numEq T (fun x => (correct (n x) (m x) (F x)).length)
  exact plus input W (plus input K K)

theorem parse (input : Fits r u) (N : Computes r u (digits n)) (M : Computes r u (digits m))
    (K : Computes r u (digits k)) (D : Layouts r u F)
    {s : ∀ x, Bits (sender (sourceCode (n x) (m x)) (F x) (k x + 1)).width}
    (S : Computes r u (fun x => List.ofFn (s x))) :
    Post r u (fun x => (program (sourceCode (n x) (m x)) (F x) (k x)).tape (s x)) ∧
    Computes r u (fun x => List.ofFn ((program (sourceCode (n x) (m x)) (F x) (k x)).padFirst (s x))) ∧
    Computes r u (fun x => List.ofFn ((program (sourceCode (n x) (m x)) (F x) (k x)).padSecond (s x))) := by
  have T := WordAlgorithmSegments.count input (D true) (widths N)
  have W := numEq T (fun x => (correct (n x) (m x) (F x)).length)
  obtain ⟨A,B⟩ := HonestImplementationSplit.split (b := fun x => k x+1+(k x+1)) (v := s) input W S
  exact ⟨read (F := F) input N M (D true) A,
    HonestImplementationSplit.split (b := fun x => k x+1) input (plus input K (number input 1)) B⟩

end OwfCommit.HonestImplementationTapeRead
