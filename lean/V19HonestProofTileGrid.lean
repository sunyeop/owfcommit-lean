import V19HonestProofTileFold

/-! Compute both traversals for the selected grid entry. -/
namespace OwfCommit.V19HonestProofTileGrid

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
open V19HonestProofTileSize (charge node_count)
open V19Parameters (depth widths output rootSpec)
open V19PublicKey V19IndexedWireHash
open V19HonestProofTileFold (Layers)
open V19HonestProofBlueprint (selected)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Layouts {X : Type} (r : X → ℕ) (u : X → Word) (F : X → Shape) :=
  ∀ post, Data r u (fun _ => code) (fun x => list post (F x))

variable {X : Type} {r n : X → ℕ} {u : X → Word} {S : X → Shape}

theorem Layouts.sub (L : Layouts r u S) {Y : Type} (p : Y → X) {v : Y → Word}
    (U : Computes (fun y => r (p y)) v (fun y => u (p y))) :
    Layouts (fun y => r (p y)) v (fun y => S (p y)) :=
  fun b => U.seq ((L b).restrict p)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)

theorem build (input : Fits r u) (N : Computes r u (digits n))
    (D : Computes r u (digits fun x => d (n x)))
    (A : Computes r u (digits fun x => V19Grid.rootPred F (n x)+1))
    (ok : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val)) :
    Layouts r u (fun x => selected K f (ok x) (i x)) := by
  let W := fun x => widths (d (n x)) (V19Grid.thresholdAt K f (n x) (ok x) (i x)) (ok x)
  have Av : Layers r u (fun x => depth (n x)) W := by
    constructor
    intro Y p v j h U J hj
    exact V19HonestProofSpec.atLevel K f (n := fun y => n (p y)) (i := fun y => i (p y))
      h (U.seq (N.restrict p)) (U.seq (D.restrict p)) (U.seq (A.restrict p))
      (fun y => ok (p y)) (U.seq (I.restrict p)) J hj
  intro post
  have L := V19HonestProofTileFold.regular input (logTwo input N) (bound7 input N) Av post
  have M := numEq (V19RoutineProofSequence.count input L)
    (fun x => V19HonestProofTiles.length post (W x) (depth (n x)) 0)
  have C := V19HonestProofTileCode.copies input A M L
  have R := V19HonestProofSpec.atRoot K f (i := i) input N A ok I
  let root := fun x => rootSpec (n x) (V19Grid.rootPred F (n x)+1)
    (V19Grid.thresholdAt K f (n x) (ok x) (i x)).2.2 (Nat.zero_lt_succ _)
  have V := V19HonestProofTileCode.parent input (number input 0) A M (R false) (R true)
  apply (placeCode (v := fun x => rootTile 0 (V19Grid.rootPred F (n x)+1) (subtreeSize (depth (n x)))
    (root x false,root x true)) input post V C).output
  intro x
  exact congrArg (serial code) (V19HonestProofTiles.crown post (W x) _ _ _).symm

end OwfCommit.V19HonestProofTileGrid
