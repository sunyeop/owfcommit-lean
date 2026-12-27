import OwfCommit.Protocol.HonestImplementation.Loaded

/-! All actions for arbitrary messages and openings on a loaded native tree. -/
namespace OwfCommit.HonestImplementationTreeSender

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
open HonestImplementationAdapt (Aligned)
open HonestImplementationLoaded (Loaded)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b s d m w : X → ℕ} {u : X → Word} {t : X → Transcript}
    {H : X → Primitives} {F : X → Shape}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {z : ∀ x, Bits (s x)} {f : ∀ x, (T x).First}

theorem send₁ (input : Fits r u) (L : Loaded r u T z) (P : History r u t) :
    Computes r u (fun x => (T x).firstSend (z x) (t x)) := by
  obtain ⟨_,_,_,A,R⟩ := L.certificate
  exact (HonestImplementationActions.send₁ input R P).output
    (fun x => ((A x).send₁ (z x) (t x)).symm)

theorem send₂ (input : Fits r u) (L : Loaded r u T z) (F : Encoded r u T f) (P : History r u t) :
    Computes r u (fun x => (T x).secondSend (z x) (f x) (t x)) := by
  obtain ⟨_,_,_,A,R⟩ := L.certificate
  exact (HonestImplementationActions.send₂ input R F P).output
    (fun x => ((A x).send₂ (z x) (f x) (t x)).symm)

theorem root₁ (input : Fits r u) (L : Loaded r u T z) (P : History r u t) :
    Computes r u (fun x => List.ofFn ((T x).firstPrivate (z x) (t x))) := by
  obtain ⟨_,_,_,A,R⟩ := L.certificate
  exact (HonestImplementationActions.root₁ input R P).output
    (fun x => congrArg List.ofFn ((A x).root₁ (z x) (t x)).symm)

theorem root₂ (input : Fits r u) (L : Loaded r u T z) (F : Encoded r u T f) (P : History r u t) :
    Computes r u (fun x => List.ofFn ((T x).secondPrivate (z x) (f x) (t x))) := by
  obtain ⟨_,_,_,A,R⟩ := L.certificate
  exact (HonestImplementationActions.root₂ input R F P).output
    (fun x => congrArg List.ofFn ((A x).root₂ (z x) (f x) (t x)).symm)

theorem open₁ (input : Fits r u) (L : Loaded r u T z) (P : History r u t) :
    Computes r u (fun x => (T x).firstOpen (z x) (t x)) := by
  obtain ⟨_,_,_,A,R⟩ := L.certificate
  exact (HonestImplementationActions.open₁ input R P).output
    (fun x => ((A x).open₁ (z x) (t x)).symm)

theorem open₂ (input : Fits r u) (L : Loaded r u T z) (F : Encoded r u T f) (P : History r u t) :
    Computes r u (fun x => (T x).secondOpen (z x) (f x) (t x)) := by
  obtain ⟨_,_,_,A,R⟩ := L.certificate
  exact (HonestImplementationActions.open₂ input R F P).output
    (fun x => ((A x).open₂ (z x) (f x) (t x)).symm)

end

end OwfCommit.HonestImplementationTreeSender
