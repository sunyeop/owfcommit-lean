import OwfCommit.Protocol.HonestImplementation.TileSize

/-! Generating a regular subtree in bounded space, including all child references. -/
namespace OwfCommit.HonestImplementationTileFold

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
open HonestImplementationTileSize (charge node_count)
open ThresholdParameters (depth widths output rootSpec)
open PublicHashKey IndexedWireHash
set_option quotPrecheck false
set_option maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r h : X → ℕ} {u : X → Word} {W : X → ℕ → NodeSpec × NodeSpec}

structure Layers (r : X → ℕ) (u : X → Word) (h : X → ℕ)
    (W : X → ℕ → NodeSpec × NodeSpec) : Prop where
  read : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {j : Y → ℕ}, Fits (fun i => r (p i)) v →
    Computes (fun i => r (p i)) v (fun i => u (p i)) →
    Computes (fun i => r (p i)) v (digits j) → (∀ i, j i ≤ h (p i)) →
    ∀ b, Spec (fun i => r (p i)) v (fun i => pick b (W (p i) (j i)))

theorem capacity (input : Fits r u) (H : Computes r u (digits h))
    (power : Poly r (fun x => 7^h x)) (D : Layers r u h W) (post : Bool) :
    Fits (GateArithmeticTable.source h r) (fun i : Range h =>
      serial code (list post (Shape.regular (W i.1) i.2.val 0))) := by
  let k := fun x => h x+1
  have K := plus input H (number input 1)
  have R := room input K
  have A := D.read (fun i : Range k => i.1) R (WordAlgorithmPair.tail R)
    (GateArithmeticTable.index input K) (fun i => Nat.le_of_lt_succ i.2.isLt)
  have Z := cat R (specCode R (A false)) (specCode R (A true))
  obtain ⟨c,d,len⟩ := fits_of_computes Z R
  let B := fun x => 2*7^h x
  let C := fun x => c*(r x+1)^d
  have b : Poly r B := (const r 2).mul power
  have cost : Poly r C := ⟨c,d,fun _ => le_rfl⟩
  have limit := (b.mul ((const r 48).mul ((b.add cost).add (const r 1)))).add (const r 1)
  apply (limit.restrict (fun i : Range h => i.1)).mono
  intro i
  have le := i.2.isLt.le
  have count : subtreeSize i.2.val ≤ B i.1 :=
    (Nat.le_add_right _ _).trans ((node_count _).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) le)))
  have L (j : Fin (h i.1+1)) :
      (spec (W i.1 j.val).1).length + (spec (W i.1 j.val).2).length ≤ C i.1 := by
    have v := len ⟨i.1,j⟩
    dsimp only at v
    rw [List.length_append] at v
    exact v
  rw [serial_size]
  exact Nat.add_le_add_right ((HonestImplementationTileSize.bound post _ L i.2.val 0 le
    (by rw [zero_add]; exact count)).trans (Nat.mul_le_mul_right _ count)) 1

theorem advance {j : X → ℕ} (input : Fits r u) (post : Bool)
    (S : ∀ b, Spec r u (fun x => pick b (W x (j x+1))))
    (L : Data r u (fun _ => code) (fun x => list post (Shape.regular (W x) (j x) 0))) :
    Data r u (fun _ => code) (fun x => list post (Shape.regular (W x) (j x+1) 0)) := by
  have M := numEq (WordAlgorithmSequence.count input L)
    (fun x => HonestImplementationTiles.length post (W x) (j x) 0)
  have V := HonestImplementationTileCode.parent input (number input 0) (number input 7) M (S false) (S true)
  have C := HonestImplementationTileCode.copies input (number input 7) M L
  apply (placeCode (v := fun x => rootTile 0 7 (subtreeSize (j x)) (W x (j x+1)))
    input post V C).output
  intro x
  exact congrArg (serial code) (HonestImplementationTiles.build post (W x) (j x)).symm

theorem regular (input : Fits r u) (H : Computes r u (digits h))
    (power : Poly r (fun x => 7^h x)) (D : Layers r u h W) (post : Bool) :
    Data r u (fun _ => code) (fun x => list post (Shape.regular (W x) (h x) 0)) := by
  have A := D.read id input (identity _ u) (number input 0) (fun _ => Nat.zero_le _)
  have start := HonestImplementationTileCode.source input (number input 0) (A false) (A true)
  let f := fun x j => serial code (list post (Shape.regular (W x) j 0))
  have Z : Computes r u (fun x => f x 0) := by
    have pe : ∀ x, list post (Shape.regular (W x) 0 0) = [⟨0,(W x 0).1,(W x 0).2,true,[]⟩] :=
      fun _ => rfl
    exact (WordAlgorithmData.singleton (e := fun _ => code)
      (z := fun x => ⟨0,(W x 0).1,(W x 0).2,true,[]⟩) input start).output
        (fun x => congrArg (serial code) (pe x).symm)
  apply WordAlgorithmFold.fold (f := f) input H Z (capacity input H power D post)
  intro R orig J prev
  let p := fun i : Range h => i.1
  have S := D.read p R orig (plus R J (number R 1)) (fun i => i.2.isLt)
  exact advance (W := fun i => W (p i)) (j := fun i => i.2.val) R post S prev

end OwfCommit.HonestImplementationTileFold
