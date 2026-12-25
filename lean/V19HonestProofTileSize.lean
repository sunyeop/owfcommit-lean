import V19HonestProofTileCode

/-! Control the cost of explicit identifiers, references and widths throughout the recursive table construction. -/
namespace OwfCommit.V19HonestProofTileSize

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def charge (B c : ℕ) := 48*(B+c+1)

theorem node_count (j : ℕ) : subtreeSize j + 1 ≤ 2 * 7^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [subtreeSize,pow_succ]
    omega

theorem kid_size (s m B : ℕ) (h : s+1+7*m ≤ B) :
    total ones (rangeIds s 7 m) ≤ 7*(2*B+2) := by
  rw [rangeIds,total_ofFn]
  have v : (∑ i : Fin 7, cost ones (s+1+i.val*m)) ≤ ∑ _ : Fin 7, (2*B+2) := by
    apply Finset.sum_le_sum
    intro i _
    have y := Nat.mul_le_mul_right m i.isLt.le
    simp only [cost,ones,List.length_replicate]
    omega
  simpa using v

theorem local_cost {B c : ℕ} (v : Tile) (site : v.id ≤ B)
    (width : (spec v.first).length + (spec v.second).length ≤ c)
    (kids : total ones v.children ≤ 7*(2*B+2)) :
    cost code v ≤ charge B c := by
  simp only [cost,code,pack_len,List.length_append,GraphWire.frame_length,
    List.length_cons,serial_size,charge]
  omega

theorem place_cost (post : Bool) (v : Tile) (l : List Tile) :
    total code (place post v l) = cost code v + total code l := by
  cases post
  · rfl
  · change total code (l ++ [v]) = _
    rw [total_append,total_cons,show total code [] = 0 from rfl]
    omega

theorem gathered {α : Type} {k : ℕ} (e : α → Word) (l : Fin k → List α) :
    total e (gather l) = ∑ i, total e (l i) := by
  induction k with
  | zero => simp [gather,total]
  | succ k ih =>
    rw [gather,List.ofFn_succ,List.flatten_cons,total_append,Fin.sum_univ_succ]
    exact congrArg (total e (l 0) + ·) (ih (fun i => l i.succ))

theorem bound (post : Bool) (W : ℕ → NodeSpec × NodeSpec) {B c h : ℕ}
    (limit : ∀ i : Fin (h+1), (spec (W i.val).1).length + (spec (W i.val).2).length ≤ c)
    (j s : ℕ) (le : j ≤ h) (ok : s+subtreeSize j ≤ B) :
    total code (list post (Shape.regular W j s)) ≤ subtreeSize j * charge B c := by
  induction j generalizing s with
  | zero =>
    change cost code ⟨s,(W 0).1,(W 0).2,true,[]⟩ + 0 ≤ 1*charge B c
    rw [Nat.add_zero,one_mul]
    exact local_cost _ ((Nat.le_add_right _ _).trans ok) (limit 0) (Nat.zero_le _)
  | succ j ih =>
    rw [V19HonestProofTiles.regular,place_cost,gathered,subtreeSize,Nat.add_mul,one_mul,
      Nat.mul_assoc]
    rw [subtreeSize] at ok
    apply Nat.add_le_add
    · exact local_cost _ ((Nat.le_add_right _ _).trans ok)
        (limit ⟨j+1,by omega⟩) (kid_size s _ B (by omega))
    · have z : 7*(subtreeSize j * charge B c) =
          ∑ _ : Fin 7, (subtreeSize j * charge B c) := by simp
      rw [z]
      apply Finset.sum_le_sum
      intro i _
      apply ih _ (by omega)
      have y := Nat.mul_le_mul_right (subtreeSize j) i.isLt
      rw [Nat.succ_mul] at y
      omega

end OwfCommit.V19HonestProofTileSize
