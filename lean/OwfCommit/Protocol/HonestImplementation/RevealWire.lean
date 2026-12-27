import OwfCommit.Protocol.HonestImplementation.SendWire

/-! Serialize each opening branch and implement all local sender messages. -/
namespace OwfCommit.HonestImplementationRevealWire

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
open TwoPhaseCommitment.CopySetup (Header firstPart secondPart)
open HonestImplementationSetup (Ready)
open HonestImplementationRoute (route dispatch optional secondPartData offset)
open HonestImplementationSendWire (Prepared)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TwoPhaseCommitment.CopySetup.reveal from OwfCommit.Commitment.TwoPhaseCommitment

variable {X : Type} {r n a b s d : X → ℕ} {u : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {z : ∀ x, Bits ((S x).senderCoins (s x))} {bit : X → Bool}

theorem late (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit) :
    Computes r u (fun x => (((S x).recordedFirst (T x) (t x)).map fun p =>
        bit x :: (T x).secondOpen ((S x).senderTreeTape (z x)) p.2
          (secondPart (r₁ := a x) (r₂ := b x) (t x))).getD []) := by
  have W := secondPartData input D.widths P
  apply optional input (HonestImplementationRecorded.accepted input D P)
  intro Y p g e
  have h := Poly.restrict input p
  have V := HonestImplementationRecorded.read h (D.sub p) (P.restrict p) e
  exact cat h (B.restrict p) (HonestImplementationTreeSender.open₂ h (L.sub p) V (W.restrict p))

theorem reveal (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit)
    (G : Computes r u (fun x => List.ofFn ((S x).sigma (z x)))) :
    Computes r u (fun x => OwfCommit.TwoPhaseCommitment.CopySetup.reveal (S x) (T x) (bit x) (z x) (t x)) := by
  have Y := late (z := z) input D L P B
  have N := cat input B G
  apply defaultCase input (HonestImplementationHeaders.parse input D.widths P) (literal input [])
  · intro x e
    simp [OwfCommit.TwoPhaseCommitment.CopySetup.reveal,e]
  intro U p g e
  have h := Poly.restrict input p
  have K := HonestImplementationHeaders.unpack h (D.sub p).widths (P.restrict p) e
  apply (byBit h K.phase (Y.restrict p) (N.restrict p)).output
  intro i
  cases eq : (g i).second <;> simp [OwfCommit.TwoPhaseCommitment.CopySetup.reveal,e i,eq]

theorem copy (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => ((S x).copyCode (T x)).send (bit x) (z x) (t x)) ∧
      Computes r u (fun x => ((S x).copyCode (T x)).reveal (bit x) (z x) (t x)) := by
  obtain ⟨G,K,_⟩ := HonestImplementationSplit.sender (s := s) (v := z) input D.widths Z
  exact ⟨HonestImplementationSendWire.send (z := z) input D L P B G K,reveal (z := z) input D L P B G⟩

end

end OwfCommit.HonestImplementationRevealWire
