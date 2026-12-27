import OwfCommit.Protocol.HonestImplementation.Draw

/-! Finite programs for every sender action including the checked second phase. -/
namespace OwfCommit.HonestImplementationActions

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
open HonestImplementationTapeRead (Post)
open HonestImplementationTileGrid (Layouts)
open HonestImplementationPreorder (Parts Pre)
open HonestImplementationAtomJobs (argFor first second parent jobs1 jobs2 root1 root2)
open WordAlgorithmStream (stream combine)
open HonestImplementationImages (skeleton expected)
open HonestImplementationForest (blank)
open TreeOpeningCodec (firstEncode treeEncode unary)
open HonestImplementationCell (initial finalPart initCell endCell first_eq second_eq expected_eq)
open HonestImplementationPreorder (parts)
open HonestImplementationChildren (find)
open NativeHonestTree (completion send)
open HonestImplementationPublic (original)
open HonestImplementationJobData (firstJobs secondJobs)
open HonestImplementationCases (andThen)
open HonestImplementationResult (privateBits firstResult secondResult)
open NativeHonestTree (Program)
open HonestImplementationTreeBits (sourceCode)
open NativeTape.Reader (program sender tree_shape)
open HonestImplementationGate (Encoded)
open ThresholdParameters (depth output widths)
open HonestImplementationBlueprint (selected)
open PublicHashKey IndexedWireHash
open HonestImplementationDraw (Draw Computed)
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
  HonestImplementationInterpreter.send input D.jobs₁ P

theorem root₁ (input : Fits r u) (D : Computed r u H z) (P : History r u t) :
    Computes r u (fun x => List.ofFn ((z x).root₁ (H x) (t x))) :=
  privateBits (g := fun x => (z x).tape.firstTree (H x).image) input D.jobs₁ P
    (fun x => (root1 ..).trans (D.zero x)) D.pad₁

theorem open₁ (input : Fits r u) (D : Computed r u H z) (P : History r u t) :
    Computes r u (fun x => (z x).open₁ (H x) (t x)) :=
  HonestImplementationResult.first input D.pre D.engine D.jobs₁ P

theorem ready (input : Fits r u) (D : Computed r u H z)
    (F : Computes r u (fun x => firstEncode (f x))) :
    Bit r u (fun x => (z x).ready (H x) (f x)) ∧ History r u (fun x => original (f x)) := by
  have R := HonestImplementationPublic.first input D.engine F
  have M := HonestImplementationDisclose.check input D.pre D.engine
  exact ⟨both input R.check (HonestImplementationPublic.images (T := fun x => (z x).tape) input M R),
    R.wire⟩

theorem send₂ (input : Fits r u) (D : Computed r u H z)
    (F : Computes r u (fun x => firstEncode (f x))) (P : History r u t) :
    Computes r u (fun x => (z x).send₂ (H x) (f x) (t x)) :=
  byBit input (ready input D F).1 (HonestImplementationInterpreter.send input D.jobs₂ P)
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
  exact byBit input check (HonestImplementationResult.second input D.pre H D.jobs₁ D.jobs₂ W P)
    (literal input [])

end OwfCommit.HonestImplementationActions
