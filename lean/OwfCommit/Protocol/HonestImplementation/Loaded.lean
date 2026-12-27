import OwfCommit.Protocol.HonestImplementation.Adapt

/-! Read the selected prefix, establish the shape invariant and prepare all sender actions. -/
namespace OwfCommit.HonestImplementationLoaded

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b s d m w : X → ℕ} {u : X → Word} {t : X → Transcript}
    {H : X → Primitives} {F : X → Shape}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {z : ∀ x, Bits (s x)} {f : ∀ x, (T x).First}

structure Loaded (r : X → ℕ) (u : X → Word)
    (T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)) (z : ∀ x, Bits (s x)) : Prop where
  certificate : ∃ (m w : X → ℕ) (F : X → Shape) (A : ∀ x, Aligned (m x) (w x) (F x) (T x)),
    Computed r u H (fun x => HonestImplementationAdapt.read (m := m x) (w := w x) (n := n x)
      (F x) (A x).le (z x))

theorem Loaded.sub (L : Loaded r u T z) {Y : Type} (p : Y → X) :
    Loaded (fun y => r (p y)) (fun y => u (p y)) (fun y => T (p y)) (fun y => z (p y)) := by
  obtain ⟨m,w,F,A,R⟩ := L.certificate
  exact ⟨_,_,_,fun y => A (p y),HonestImplementationActions.sub R p⟩

theorem load (input : Fits r u) (E : Engine r u H)
    (M : Computes r u (digits m)) (W : Computes r u (digits w)) (N : Computes r u (digits n))
    (D : Layouts r u F) (A : ∀ x, Aligned (m x) (w x) (F x) (T x))
    (Z : Computes r u (fun x => List.ofFn (z x))) : Loaded r u T z := by
  let P := fun x => program (sourceCode (m x) (w x)) (F x) (n x)
  let v := fun x => ProtocolGrid.prefixBits (A x).le (z x)
  let g := fun x => Draw.read (P x) (v x)
  have eq (x : X) : shapeOf (g x).tape = F x := tree_shape _ _ _
  have K := HonestImplementationTapeRead.senderWidth w input M (plus input N (number input 1)) D
  have V := (take input Z K).output (fun x => prefix_eq (A x).le (z x))
  obtain ⟨B,J,R⟩ := HonestImplementationTapeRead.parse (s := v) input M W N D V
  have G : Layouts r u (fun x => shapeOf (g x).tape) := by
    intro b
    exact (D b).output (fun x => congrArg (fun S => serial code (list b S)) (eq x).symm)
  exact ⟨m,w,F,A,HonestImplementationDraw.compute (z := g) input E B G
    (fun x => (eq x).symm ▸ (A x).valid) (fun x => (eq x).symm ▸ (A x).zero) J R⟩

end

end OwfCommit.HonestImplementationLoaded
