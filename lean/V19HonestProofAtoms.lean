import V19HonestProofTileCode
import V19RoutineProofSegments

/-! The same labelled tape read in preorder and in execution order. -/
namespace OwfCommit.V19HonestProofAtoms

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Atom where
  tile : Tile
  preimage : Word
  first : Bits tile.first.seedWidth
  second : Bits tile.second.seedWidth

def leaf (j : ℕ) (w : Word) (p q : NodeTape) : Atom :=
  ⟨⟨j,p.spec,q.spec,true,[]⟩,w,p.seed,q.seed⟩

def branch (j : ℕ) (p q : NodeTape) {k : ℕ} (ch : Fin k → TwoPhaseTape) : Atom :=
  ⟨⟨j,p.spec,q.spec,false,List.ofFn (fun i => top (shapeOf (ch i)))⟩,[],p.seed,q.seed⟩

def flatten (post : Bool) : TwoPhaseTape → List Atom
  | .source j w p q => [leaf j w p q]
  | .parent j p q _ ch =>
      place post (branch j p q ch) (gather fun i => flatten post (ch i))

theorem tiles (post : Bool) (T : TwoPhaseTape) :
    (flatten post T).map Atom.tile = list post (shapeOf T) := by
  induction T with
  | source => rfl
  | parent j p q k ch ih =>
    simp only [flatten,place_map,gather_map,shapeOf,list,ih,branch]

theorem ids (F : Shape) : (list false F).map Tile.id = F.ids := by
  induction F with
  | source => rfl
  | parent j p q k ch ih =>
    rw [list,place_map,gather_map]
    simp only [ih,place,Bool.false_eq_true,ite_false,Shape.ids,gather]

theorem identifiers (T : TwoPhaseTape) :
    (flatten false T).map (fun a => a.tile.id) = (shapeOf T).ids := by
  rw [← ids,← tiles,List.map_map]
  rfl

theorem perm_gather {α : Type} {k : ℕ} {a b : Fin k → List α}
    (h : ∀ i, (a i).Perm (b i)) : (gather a).Perm (gather b) := by
  induction k with
  | zero => simp [gather]
  | succ k ih =>
    rw [gather,List.ofFn_succ,List.flatten_cons,gather,List.ofFn_succ,List.flatten_cons]
    exact (h 0).append (ih (a := fun i => a i.succ) (b := fun i => b i.succ) (fun i => h i.succ))

theorem perm (T : TwoPhaseTape) : (flatten false T).Perm (flatten true T) := by
  induction T with
  | source => exact List.Perm.refl _
  | parent j p q k ch ih =>
    simp only [flatten,place,Bool.false_eq_true,ite_false,ite_true]
    apply ((perm_gather ih).cons _).trans
    exact List.perm_append_comm (l₁ := [_])

def encode (a : Atom) : Word :=
  frame (code a.tile) ++ (frame a.preimage ++ (frame (List.ofFn a.first) ++ List.ofFn a.second))

end OwfCommit.V19HonestProofAtoms
