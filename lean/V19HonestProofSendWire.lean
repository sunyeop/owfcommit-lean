import V19HonestProofTreeSender
import V19HonestProofRoute

/-! Local sender including the first mask, target hash, branch word and checked replay. -/
namespace OwfCommit.V19HonestProofSendWire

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section Single
variable {H : Primitives} {n a b s d : ℕ} (S : CopySetup H n)
    (T : TreeCode H n a b s d) (bit : Bool) (z : Bits (S.senderCoins s)) (t : Transcript)

def publish (a : ℕ) := ((S.maskKey (r₁ := a) t).map fun k =>
  H.targetHash (List.ofFn k.2) (List.ofFn (S.sigma z))).getD []

def revealFirst := ((S.parseHeader (r₁ := a) t).map fun head =>
  if head.second then List.ofFn (S.sigma z) ++
    T.firstOpen (S.senderTreeTape z) (firstPart (r₁ := a) t)
  else List.ofFn (S.seed z) ++ [bit.xor (H.bitHash (List.ofFn (S.seed z))
    (List.ofFn (S.sigma z)))]).getD []

def later := ((S.recordedFirst T t).map fun p =>
  if t.length-a-3 < b then T.secondSend (S.senderTreeTape z) p.2 (secondPart (r₁ := a) (r₂ := b) t)
  else if t.length-a-3 = b then
    List.ofFn (maskBit (T.secondPrivate (S.senderTreeTape z) p.2
      (secondPart (r₁ := a) (r₂ := b) t)) bit)
  else []).getD []

theorem formula :
    S.sendWire T bit z t = route t.length a (T.firstSend (S.senderTreeTape z) t)
      (List.ofFn (maskString (T.firstPrivate (S.senderTreeTape z) (firstPart (r₁ := a) t))
        (S.sigma z))) (publish S z t a) (revealFirst S T bit z t) (later S T bit z t) := by
  unfold CopySetup.sendWire route publish revealFirst later
  split
  · rfl
  · rcases t.length-a with _|(_|(_|k)) <;> rfl
end Single

variable {X : Type} {r n a b s d : X → ℕ} {u : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {z : ∀ x, Bits ((S x).senderCoins (s x))} {bit : X → Bool}

abbrev Prepared (r : X → ℕ) (u : X → Word) (S : ∀ x, CopySetup (H x) (n x))
    (T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x))
    (z : ∀ x, Bits ((S x).senderCoins (s x))) :=
  Loaded r u T (fun x => (S x).senderTreeTape (z x))

theorem publication (input : Fits r u) (D : Ready r u S T) (P : History r u t)
    (G : Computes r u (fun x => List.ofFn ((S x).sigma (z x)))) :
    Computes r u (fun x => publish (S x) (z x) (t x) (a x)) := by
  unfold publish
  apply optional input (V19HonestProofHeaders.key input D.widths P)
  intro Y p k e
  have h := Poly.restrict input p
  have A := D.sub p
  have K := V19HonestProofHeaders.key_data h A.widths (P.restrict p) e
  exact (A.ops h).target K (G.restrict p)

theorem early (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit)
    (G : Computes r u (fun x => List.ofFn ((S x).sigma (z x))))
    (Z : Computes r u (fun x => List.ofFn ((S x).seed (z x)))) :
    Computes r u (fun x => revealFirst (S x) (T x) (bit x) (z x) (t x)) := by
  have O := V19HonestProofTreeSender.open₁ input L (headPart input P D.widths.first)
  have Y := cat input G O
  have N := cat input Z (V19RoutineProofBit.xor input B ((D.ops input).bit Z G))
  unfold revealFirst
  apply optional input (V19HonestProofHeaders.parse input D.widths P)
  intro Y' p g e
  have h := Poly.restrict input p
  have K := V19HonestProofHeaders.unpack h (D.sub p).widths (P.restrict p) e
  exact byBit h K.phase (Y.restrict p) (N.restrict p)

theorem late (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit) :
    Computes r u (fun x => later (S x) (T x) (bit x) (z x) (t x)) := by
  have J := offset input D.widths P
  have W := secondPartData input D.widths P
  unfold later
  apply optional input (V19HonestProofRecorded.accepted input D P)
  intro Y p g e
  have h := Poly.restrict input p
  have A := D.sub p
  have V := V19HonestProofRecorded.read h A (P.restrict p) e
  have Y₀ := V19HonestProofTreeSender.send₂ h (L.sub p) V (W.restrict p)
  have R := V19HonestProofTreeSender.root₂ h (L.sub p) V (W.restrict p)
  have N := V19HonestProofPacket.mask h R (B.restrict p)
  exact iteWord h (natLt h (J.restrict p) A.widths.second) Y₀
    (iteWord h (natEq h (J.restrict p) A.widths.second) N (literal h []))

theorem send (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit)
    (G : Computes r u (fun x => List.ofFn ((S x).sigma (z x))))
    (Z : Computes r u (fun x => List.ofFn ((S x).seed (z x)))) :
    Computes r u (fun x => (S x).sendWire (T x) (bit x) (z x) (t x)) := by
  have F := V19HonestProofTreeSender.send₁ input L P
  have R := V19HonestProofTreeSender.root₁ input L (headPart input P D.widths.first)
  have X₀ := xorWords input R G
  have Y := publication (z := z) input D P G
  have A := early (z := z) input D L P B G Z
  have Q := late (z := z) input D L P B
  exact (dispatch input (sizeOfTrace input P) D.widths.first F X₀ Y A Q).output
    (fun _ => (formula ..).symm)

end

end OwfCommit.V19HonestProofSendWire
