import V19HonestProofJob
import V19RoutineProofMapM
import V19HonestProofSplit
import V19HonestProofTraverse

/-! Public node descriptors with exact identifiers and child references. A shift translates a whole regular subtree in either traversal order. -/
namespace OwfCommit.V19HonestProofTiles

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Tile where
  id : ℕ
  first : NodeSpec
  second : NodeSpec
  leaf : Bool
  children : List ℕ

def top : Shape → ℕ
  | .source j _ _ => j
  | .parent j _ _ _ _ => j

def place {α : Type} (post : Bool) (a : α) (l : List α) :=
  if post then l ++ [a] else a :: l

def list (post : Bool) : Shape → List Tile
  | .source j p q => [⟨j,p,q,true,[]⟩]
  | .parent j p q _ ch =>
      place post ⟨j,p,q,false,List.ofFn fun i => top (ch i)⟩
        (gather fun i => list post (ch i))

def shift (z : ℕ) (t : Tile) : Tile :=
  {t with id := z+t.id, children := t.children.map (z+·)}

def rangeIds (z k width : ℕ) := List.ofFn fun i : Fin k => z+1+i.val*width

def rootTile (z k width : ℕ) (pq : NodeSpec × NodeSpec) : Tile :=
  ⟨z,pq.1,pq.2,false,rangeIds z k width⟩

theorem top_reg (W : ℕ → NodeSpec × NodeSpec) (j z : ℕ) : top (Shape.regular W j z) = z := by
  cases j <;> rfl

theorem place_map {α β : Type} (f : α → β) (post : Bool) (a : α) (l : List α) :
    (place post a l).map f = place post (f a) (l.map f) := by
  cases post <;> simp [place]

theorem gather_map {α β : Type} {k : ℕ} (f : α → β) (a : Fin k → List α) :
    (gather a).map f = gather (fun i => (a i).map f) := by
  simp [gather,List.map_flatten,List.map_ofFn,Function.comp_def]

theorem regular (post : Bool) (W : ℕ → NodeSpec × NodeSpec) (j z : ℕ) :
    list post (Shape.regular W (j+1) z) =
      place post (rootTile z 7 (subtreeSize j) (W (j+1)))
        (gather (fun i : Fin 7 => list post (Shape.regular W j (z+1+i.val*subtreeSize j)))) := by
  simp only [Shape.regular,list,rootTile,rangeIds,top_reg]

theorem root_shift (s z k w : ℕ) (p : NodeSpec × NodeSpec) :
    shift s (rootTile z k w p) = rootTile (s+z) k w p := by
  simp [shift,rootTile,rangeIds,List.map_ofFn,Function.comp_def,Nat.add_assoc]

theorem translate (post : Bool) (W : ℕ → NodeSpec × NodeSpec) (j s z : ℕ) :
    (list post (Shape.regular W j z)).map (shift s) =
      list post (Shape.regular W j (s+z)) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [regular,place_map,root_shift,gather_map,regular]
    simp only [ih,Nat.add_assoc]

def replicate (n width : ℕ) (l : List Tile) :=
  gather fun i : Fin n => l.map (shift (1+i.val*width))

theorem build (post : Bool) (W : ℕ → NodeSpec × NodeSpec) (j : ℕ) :
    list post (Shape.regular W (j+1) 0) =
      place post (rootTile 0 7 (subtreeSize j) (W (j+1)))
        (replicate 7 (subtreeSize j) (list post (Shape.regular W j 0))) := by
  rw [regular]
  simp only [replicate,translate,Nat.add_zero]

theorem crown (post : Bool) (W : ℕ → NodeSpec × NodeSpec) (j k : ℕ) (p : NodeSpec × NodeSpec) :
    list post (Shape.v19 k j p W) =
      place post (rootTile 0 k (subtreeSize j) p)
        (replicate k (subtreeSize j) (list post (Shape.regular W j 0))) := by
  simp only [Shape.v19,list,rootTile,rangeIds,top_reg,replicate,translate,Nat.add_zero]

theorem length (post : Bool) (W : ℕ → NodeSpec × NodeSpec) (j z : ℕ) :
    (list post (Shape.regular W j z)).length = subtreeSize j := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [regular]
    cases post <;> simp [place,V19RoutineProofGather.measure,ih,subtreeSize,Nat.add_comm]

end OwfCommit.V19HonestProofTiles
