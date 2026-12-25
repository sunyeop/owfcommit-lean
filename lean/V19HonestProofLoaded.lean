import V19HonestProofAdapt

/-! Read the selected prefix, establish the shape invariant and prepare all sender actions. -/
namespace OwfCommit.V19HonestProofLoaded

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
    Computed r u H (fun x => V19HonestProofAdapt.read (m := m x) (w := w x) (n := n x)
      (F x) (A x).le (z x))

theorem Loaded.sub (L : Loaded r u T z) {Y : Type} (p : Y → X) :
    Loaded (fun y => r (p y)) (fun y => u (p y)) (fun y => T (p y)) (fun y => z (p y)) := by
  obtain ⟨m,w,F,A,R⟩ := L.certificate
  exact ⟨_,_,_,fun y => A (p y),V19HonestProofActions.sub R p⟩

theorem load (input : Fits r u) (E : Engine r u H)
    (M : Computes r u (digits m)) (W : Computes r u (digits w)) (N : Computes r u (digits n))
    (D : Layouts r u F) (A : ∀ x, Aligned (m x) (w x) (F x) (T x))
    (Z : Computes r u (fun x => List.ofFn (z x))) : Loaded r u T z := by
  let P := fun x => program (sourceCode (m x) (w x)) (F x) (n x)
  let v := fun x => V19Grid.prefixBits (A x).le (z x)
  let g := fun x => Draw.read (P x) (v x)
  have eq (x : X) : shapeOf (g x).tape = F x := tree_shape _ _ _
  have K := V19HonestProofTapeRead.senderWidth w input M (plus input N (number input 1)) D
  have V := (take input Z K).output (fun x => prefix_eq (A x).le (z x))
  obtain ⟨B,J,R⟩ := V19HonestProofTapeRead.parse (s := v) input M W N D V
  have G : Layouts r u (fun x => shapeOf (g x).tape) := by
    intro b
    exact (D b).output (fun x => congrArg (fun S => serial code (list b S)) (eq x).symm)
  exact ⟨m,w,F,A,V19HonestProofDraw.compute (z := g) input E B G
    (fun x => (eq x).symm ▸ (A x).valid) (fun x => (eq x).symm ▸ (A x).zero) J R⟩

end

end OwfCommit.V19HonestProofLoaded
