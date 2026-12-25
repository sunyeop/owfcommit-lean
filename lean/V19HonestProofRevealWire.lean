import V19HonestProofSendWire

/-! Serialize each opening branch and implement all local sender messages. -/
namespace OwfCommit.V19HonestProofRevealWire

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
open V19HonestProofAdapt (Aligned)
open V19HonestProofLoaded (Loaded)
open TwoPhaseCommitment.CopySetup (Header firstPart secondPart)
open V19HonestProofSetup (Ready)
open V19HonestProofRoute (route dispatch optional secondPartData offset)
open V19HonestProofSendWire (Prepared)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TwoPhaseCommitment.CopySetup.reveal from TwoPhaseCommitment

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
  apply optional input (V19HonestProofRecorded.accepted input D P)
  intro Y p g e
  have h := Poly.restrict input p
  have V := V19HonestProofRecorded.read h (D.sub p) (P.restrict p) e
  exact cat h (B.restrict p) (V19HonestProofTreeSender.open₂ h (L.sub p) V (W.restrict p))

theorem reveal (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit)
    (G : Computes r u (fun x => List.ofFn ((S x).sigma (z x)))) :
    Computes r u (fun x => OwfCommit.TwoPhaseCommitment.CopySetup.reveal (S x) (T x) (bit x) (z x) (t x)) := by
  have Y := late (z := z) input D L P B
  have N := cat input B G
  apply defaultCase input (V19HonestProofHeaders.parse input D.widths P) (literal input [])
  · intro x e
    simp [OwfCommit.TwoPhaseCommitment.CopySetup.reveal,e]
  intro U p g e
  have h := Poly.restrict input p
  have K := V19HonestProofHeaders.unpack h (D.sub p).widths (P.restrict p) e
  apply (byBit h K.phase (Y.restrict p) (N.restrict p)).output
  intro i
  cases eq : (g i).second <;> simp [OwfCommit.TwoPhaseCommitment.CopySetup.reveal,e i,eq]

theorem copy (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => ((S x).copyCode (T x)).send (bit x) (z x) (t x)) ∧
      Computes r u (fun x => ((S x).copyCode (T x)).reveal (bit x) (z x) (t x)) := by
  obtain ⟨G,K,_⟩ := V19HonestProofSplit.sender (s := s) (v := z) input D.widths Z
  exact ⟨V19HonestProofSendWire.send (z := z) input D L P B G K,reveal (z := z) input D L P B G⟩

end

end OwfCommit.V19HonestProofRevealWire
