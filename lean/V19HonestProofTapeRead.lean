import V19HonestProofTreeBits
import V19HonestProofTileGrid

/-! One uniform program reads every seed, padded source and both fallback blocks. -/
namespace OwfCommit.V19HonestProofTapeRead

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
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19HonestProofPrimitives (Ops)
open V19RoutineProofSequence (Data serial chunk total)
open V19RoutineProofGather (gather)
open V19HonestProofCases (Bit Some byTest casesOf defaultCase flag yes no)
open V19RoutineProofList (collect prefixPart concatenate)
open V19RoutineProofScan (project)
open V19RoutineProofFind (tag Found present recover search)
open V19HonestProofNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open V19HonestProofSpec (Spec)
open V19HonestProofRules (challenges)
open NativeHonestTree (Input)
open V19HonestProofJob (task arg done spec Task unpack)
open V19HonestProofCompress (compress)
open V19HonestProofProgress (report)
open V19RoutineProofMapM (tag_drop)
open NativeHonestTree (Shape TwoPhaseTape NodeTape subtreeSize)
open NativeTape (Reader)
open V19RoutineProofSequence (cost total serial_size total_append)
open V19HonestProofJob (specCode readSpec)
open V19HonestProofTraverse (Traversal)
open V19HonestProofSplit (left_eq right_eq prefix_eq)
open V19HonestProofSpec (pick row)
open V19RoutineProofGather (measure)
open V19HonestProofTiles (Tile top list place shift rangeIds rootTile)
open V19RoutineProofData (many vector)
open V19HonestProofSweep (level)
open V19HonestProofTileCode (code placeCode)
open V19RoutineProofSequence (total_cons total_ofFn)
open V19HonestProofCompute (bound7)
open NativeTape.Reader (shapeOf)
open V19HonestProofTiles (place_map gather_map)
open V19RoutineProofSegments (span span_append segments segments_append)
open V19RoutineProofSequence (chunk_append chunk_cons)
open V19Parameters (inputWidth pad)
open V19HonestProofAtoms (Atom flatten leaf encode)
open V19HashProofValid (parts)
open V19HonestProofConsume (Good valueSize segment)
open V19HonestProofTiles (place)
open NativeTape.Reader (tree bits seed tree_shape)
open V19HonestProofTreeBits (sourceCode correct)
open V19RoutineProofSegments (Widths)
open V19HonestProofTileGrid (Layouts)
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
    Widths r u (fun _ => code) (fun x => V19HonestProofConsume.size (n x)) := by
  constructor
  intro Y p v z h U E
  have D := V19HonestProofTileCode.read (v := z) h E
  exact plus h (count (a := z) h (U.seq (N.restrict p)) D.leaf)
    (plus h (seedSize h D.first) (seedSize h D.second))

theorem one (input : Fits r u) (N : Computes r u (digits n)) (M : Computes r u (digits m))
    (A : Computes r u (fun x => code (a x))) (W : Computes r u w) :
    Computes r u (fun x => V19HonestProofConsume.segment (n x) (m x) (a x) (w x)) := by
  have D := V19HonestProofTileCode.read (v := a) input A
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
  have A : Computes r u (fun x => segments (V19HonestProofConsume.size (n x))
      (V19HonestProofConsume.segment (n x) (m x)) (list true (F x)) (List.ofFn (s x))) := by
    apply V19RoutineProofSegments.read (g := fun x => V19HonestProofConsume.segment (n x) (m x))
      input L (widths N) S
    intro Y p v b z h U E B
    exact one (a := z) h (U.seq (N.restrict p)) (U.seq (M.restrict p)) E B
  refine V19RoutineProofPair.mk input (numEq (V19RoutineProofSequence.count input L) ?_) (A.output ?_)
  · intro x
    have e := V19HonestProofAtoms.tiles true ((tree (sourceCode (n x) (m x)) (F x)).read (s x))
    rw [tree_shape] at e
    exact (congrArg List.length e.symm).trans (List.length_map _)
  · intro x
    simpa only [List.append_nil] using (correct _ _ _).output (s x) []

theorem senderWidth (m : X → ℕ) (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (D : Layouts r u F) :
    Computes r u (digits fun x => (sender (sourceCode (n x) (m x)) (F x) (k x)).width) := by
  have T := V19RoutineProofSegments.count input (D true) (widths N)
  have W := numEq T (fun x => (correct (n x) (m x) (F x)).length)
  exact plus input W (plus input K K)

theorem parse (input : Fits r u) (N : Computes r u (digits n)) (M : Computes r u (digits m))
    (K : Computes r u (digits k)) (D : Layouts r u F)
    {s : ∀ x, Bits (sender (sourceCode (n x) (m x)) (F x) (k x + 1)).width}
    (S : Computes r u (fun x => List.ofFn (s x))) :
    Post r u (fun x => (program (sourceCode (n x) (m x)) (F x) (k x)).tape (s x)) ∧
    Computes r u (fun x => List.ofFn ((program (sourceCode (n x) (m x)) (F x) (k x)).padFirst (s x))) ∧
    Computes r u (fun x => List.ofFn ((program (sourceCode (n x) (m x)) (F x) (k x)).padSecond (s x))) := by
  have T := V19RoutineProofSegments.count input (D true) (widths N)
  have W := numEq T (fun x => (correct (n x) (m x) (F x)).length)
  obtain ⟨A,B⟩ := V19HonestProofSplit.split (b := fun x => k x+1+(k x+1)) (v := s) input W S
  exact ⟨read (F := F) input N M (D true) A,
    V19HonestProofSplit.split (b := fun x => k x+1) input (plus input K (number input 1)) B⟩

end OwfCommit.V19HonestProofTapeRead
