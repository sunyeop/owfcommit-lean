import V19HonestProofAtoms

/-! Parse consecutive segments while allowing arbitrary unused suffixes. -/
namespace OwfCommit.V19HonestProofConsume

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

end OwfCommit.V19HonestProofConsume
