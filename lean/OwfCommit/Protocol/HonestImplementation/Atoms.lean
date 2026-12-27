import OwfCommit.Protocol.HonestImplementation.TileCode
import OwfCommit.Machines.WordAlgorithms.Segments

/-! The same labelled tape read in preorder and in execution order. -/
namespace OwfCommit.HonestImplementationAtoms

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

end OwfCommit.HonestImplementationAtoms
