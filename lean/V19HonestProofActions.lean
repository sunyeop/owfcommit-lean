import V19HonestProofDraw

/-! Finite programs for every sender action including the checked second phase. -/
namespace OwfCommit.V19HonestProofActions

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
open V19HonestProofTapeRead (Post)
open V19HonestProofTileGrid (Layouts)
open V19HonestProofPreorder (Parts Pre)
open V19HonestProofAtomJobs (argFor first second parent jobs1 jobs2 root1 root2)
open V19RoutineProofStream (stream combine)
open V19HonestProofImages (skeleton expected)
open V19HonestProofForest (blank)
open TreeOpeningCodec (firstEncode treeEncode unary)
open V19HonestProofCell (initial finalPart initCell endCell first_eq second_eq expected_eq)
open V19HonestProofPreorder (parts)
open V19HonestProofChildren (find)
open NativeHonestTree (completion send)
open V19HonestProofPublic (original)
open V19HonestProofJobData (firstJobs secondJobs)
open V19HonestProofCases (andThen)
open V19HonestProofResult (privateBits firstResult secondResult)
open NativeHonestTree (Program)
open V19HonestProofTreeBits (sourceCode)
open NativeTape.Reader (program sender tree_shape)
open V19HonestProofGate (Encoded)
open V19Parameters (depth output widths)
open V19HonestProofBlueprint (selected)
open V19PublicKey V19IndexedWireHash
open V19HonestProofDraw (Draw Computed)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} {H : X → Primitives}
    {z : ∀ x, Draw (n x)} {t : X → Transcript} {f : X → FirstTree}

theorem sub (D : Computed r u H z) {Y : Type} (p : Y → X) :
    Computed (fun y => r (p y)) (fun y => u (p y)) (fun y => H (p y)) (fun y => z (p y)) :=
  ⟨adapt D.engine p (identity _ _),D.pre.restrict p,D.jobs₁.restrict p,D.jobs₂.restrict p,
    fun y => D.zero (p y),D.pad₁.restrict p,D.pad₂.restrict p⟩

theorem send₁ (input : Fits r u) (D : Computed r u H z) (P : History r u t) :
    Computes r u (fun x => (z x).send₁ (H x) (t x)) :=
  V19HonestProofInterpreter.send input D.jobs₁ P

theorem root₁ (input : Fits r u) (D : Computed r u H z) (P : History r u t) :
    Computes r u (fun x => List.ofFn ((z x).root₁ (H x) (t x))) :=
  privateBits (g := fun x => (z x).tape.firstTree (H x).image) input D.jobs₁ P
    (fun x => (root1 ..).trans (D.zero x)) D.pad₁

theorem open₁ (input : Fits r u) (D : Computed r u H z) (P : History r u t) :
    Computes r u (fun x => (z x).open₁ (H x) (t x)) :=
  V19HonestProofResult.first input D.pre D.engine D.jobs₁ P

theorem ready (input : Fits r u) (D : Computed r u H z)
    (F : Computes r u (fun x => firstEncode (f x))) :
    Bit r u (fun x => (z x).ready (H x) (f x)) ∧ History r u (fun x => original (f x)) := by
  have R := V19HonestProofPublic.first input D.engine F
  have M := V19HonestProofDisclose.check input D.pre D.engine
  exact ⟨both input R.check (V19HonestProofPublic.images (T := fun x => (z x).tape) input M R),
    R.wire⟩

theorem send₂ (input : Fits r u) (D : Computed r u H z)
    (F : Computes r u (fun x => firstEncode (f x))) (P : History r u t) :
    Computes r u (fun x => (z x).send₂ (H x) (f x) (t x)) :=
  byBit input (ready input D F).1 (V19HonestProofInterpreter.send input D.jobs₂ P)
    (literal input [])

theorem root₂ (input : Fits r u) (D : Computed r u H z)
    (F : Computes r u (fun x => firstEncode (f x))) (P : History r u t) :
    Computes r u (fun x => List.ofFn ((z x).root₂ (H x) (f x) (t x))) := by
  have M := privateBits (g := fun x => (z x).tape.secondTree) input D.jobs₂ P
    (fun x => (root2 ..).trans (D.zero x)) D.pad₂
  apply (byBit input (ready input D F).1 M D.pad₂).output
  intro x
  cases h : (z x).ready (H x) (f x) <;> simp only [Draw.root₂,h,Bool.false_eq_true,ite_true,ite_false]

theorem open₂ (input : Fits r u) (D : Computed r u H z)
    (F : Computes r u (fun x => firstEncode (f x))) (P : History r u t) :
    Computes r u (fun x => (z x).open₂ (H x) (f x) (t x)) := by
  obtain ⟨check,W⟩ := ready input D F
  exact byBit input check (V19HonestProofResult.second input D.pre H D.jobs₁ D.jobs₂ W P)
    (literal input [])

end OwfCommit.V19HonestProofActions
