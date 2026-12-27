import OwfCommit.Protocol.HonestImplementation.TileFold

/-! Compute both traversals for the selected grid entry. -/
namespace OwfCommit.HonestImplementationTileGrid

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
open HonestImplementationTileFold (Layers)
open HonestImplementationBlueprint (selected)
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

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

theorem build (input : Fits r u) (N : Computes r u (digits n))
    (D : Computes r u (digits fun x => d (n x)))
    (A : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1))
    (ok : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val)) :
    Layouts r u (fun x => selected K f (ok x) (i x)) := by
  let W := fun x => widths (d (n x)) (ProtocolGrid.thresholdAt K f (n x) (ok x) (i x)) (ok x)
  have Av : Layers r u (fun x => depth (n x)) W := by
    constructor
    intro Y p v j h U J hj
    exact HonestImplementationSpec.atLevel K f (n := fun y => n (p y)) (i := fun y => i (p y))
      h (U.seq (N.restrict p)) (U.seq (D.restrict p)) (U.seq (A.restrict p))
      (fun y => ok (p y)) (U.seq (I.restrict p)) J hj
  intro post
  have L := HonestImplementationTileFold.regular input (logTwo input N) (bound7 input N) Av post
  have M := numEq (WordAlgorithmSequence.count input L)
    (fun x => HonestImplementationTiles.length post (W x) (depth (n x)) 0)
  have C := HonestImplementationTileCode.copies input A M L
  have R := HonestImplementationSpec.atRoot K f (i := i) input N A ok I
  let root := fun x => rootSpec (n x) (ProtocolGrid.rootPred F (n x)+1)
    (ProtocolGrid.thresholdAt K f (n x) (ok x) (i x)).2.2 (Nat.zero_lt_succ _)
  have V := HonestImplementationTileCode.parent input (number input 0) A M (R false) (R true)
  apply (placeCode (v := fun x => rootTile 0 (ProtocolGrid.rootPred F (n x)+1) (subtreeSize (depth (n x)))
    (root x false,root x true)) input post V C).output
  intro x
  exact congrArg (serial code) (HonestImplementationTiles.crown post (W x) _ _ _).symm

end OwfCommit.HonestImplementationTileGrid
