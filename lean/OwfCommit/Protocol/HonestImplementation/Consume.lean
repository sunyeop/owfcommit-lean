import OwfCommit.Protocol.HonestImplementation.Atoms

/-! Parse consecutive segments while allowing arbitrary unused suffixes. -/
namespace OwfCommit.HonestImplementationConsume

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def valueSize (n : ℕ) (a : Tile) := if a.leaf then n else 0

def size (n : ℕ) (a : Tile) :=
  valueSize n a + (a.first.seedWidth + a.second.seedWidth)

def segment (n m : ℕ) (a : Tile) (w : Word) :=
  let x := if a.leaf then w.take n ++ List.replicate (m-n) false else []
  let t := w.drop (valueSize n a)
  frame (frame (code a) ++ (frame x ++
    (frame (t.take a.first.seedWidth) ++ t.drop a.first.seedWidth)))

structure Good {α : Type} (n m : ℕ) (l : List Tile) (R : Reader α) (f : α → List Atom) : Prop where
  length : span (size n) l = R.width
  output : ∀ (s : Bits R.width) (w : Word),
    segments (size n) (segment n m) l (List.ofFn s ++ w) = chunk encode (f (R.read s))

variable {α β : Type} {n m : ℕ} {l t : List Tile} {R : Reader α} {S : Reader β}
  {f : α → List Atom} {g : β → List Atom}

theorem Good.pair (A : Good n m l R f) (B : Good n m t S g) :
    Good n m (l ++ t) (R.pair S) (fun z => f z.1 ++ g z.2) := by
  constructor
  · rw [span_append,A.length,B.length]
    rfl
  · intro s w
    rw [segments_append,A.length,chunk_append,parts (a := R.width) (b := S.width),
      List.append_assoc,List.drop_left' List.length_ofFn,A.output,B.output]
    rfl

theorem Good.map {h : α → β} (A : Good n m l R f)
    (ok : ∀ s, f (R.read s) = g (h (R.read s))) :
    Good n m l (R.map h) g := by
  refine ⟨A.length,?_⟩
  intro s w
  exact (A.output s w).trans (congrArg (chunk encode) (ok s))

theorem vector {k : ℕ} {a : Fin k → List Tile} {P : Fin k → Reader α}
    (H : ∀ i, Good n m (a i) (P i) f) :
    Good n m (gather a) (Reader.vec k P) (fun v => gather fun i => f (v i)) := by
  induction k with
  | zero =>
    constructor
    · simp [gather,span,Reader.vec,Reader.pure]
    · intro s w; simp [gather,segments,chunk]
  | succ k ih =>
    rw [gather,List.ofFn_succ,List.flatten_cons,Reader.vec]
    have B := ih (a := fun i => a i.succ) (P := fun i => P i.succ) (fun i => H i.succ)
    apply ((H 0).pair B).map
    intro s
    simp only [gather,List.ofFn_succ (n := k),List.flatten_cons,Fin.cons_zero,Fin.cons_succ]

end OwfCommit.HonestImplementationConsume
