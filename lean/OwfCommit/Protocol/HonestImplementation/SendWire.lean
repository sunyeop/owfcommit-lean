import OwfCommit.Protocol.HonestImplementation.TreeSender
import OwfCommit.Protocol.HonestImplementation.Route

/-! Local sender including the first mask, target hash, branch word and checked replay. -/
namespace OwfCommit.HonestImplementationSendWire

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
  apply optional input (HonestImplementationHeaders.key input D.widths P)
  intro Y p k e
  have h := Poly.restrict input p
  have A := D.sub p
  have K := HonestImplementationHeaders.key_data h A.widths (P.restrict p) e
  exact (A.ops h).target K (G.restrict p)

theorem early (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit)
    (G : Computes r u (fun x => List.ofFn ((S x).sigma (z x))))
    (Z : Computes r u (fun x => List.ofFn ((S x).seed (z x)))) :
    Computes r u (fun x => revealFirst (S x) (T x) (bit x) (z x) (t x)) := by
  have O := HonestImplementationTreeSender.open₁ input L (headPart input P D.widths.first)
  have Y := cat input G O
  have N := cat input Z (WordAlgorithmBit.xor input B ((D.ops input).bit Z G))
  unfold revealFirst
  apply optional input (HonestImplementationHeaders.parse input D.widths P)
  intro Y' p g e
  have h := Poly.restrict input p
  have K := HonestImplementationHeaders.unpack h (D.sub p).widths (P.restrict p) e
  exact byBit h K.phase (Y.restrict p) (N.restrict p)

theorem late (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit) :
    Computes r u (fun x => later (S x) (T x) (bit x) (z x) (t x)) := by
  have J := offset input D.widths P
  have W := secondPartData input D.widths P
  unfold later
  apply optional input (HonestImplementationRecorded.accepted input D P)
  intro Y p g e
  have h := Poly.restrict input p
  have A := D.sub p
  have V := HonestImplementationRecorded.read h A (P.restrict p) e
  have Y₀ := HonestImplementationTreeSender.send₂ h (L.sub p) V (W.restrict p)
  have R := HonestImplementationTreeSender.root₂ h (L.sub p) V (W.restrict p)
  have N := HonestImplementationPacket.mask h R (B.restrict p)
  exact iteWord h (natLt h (J.restrict p) A.widths.second) Y₀
    (iteWord h (natEq h (J.restrict p) A.widths.second) N (literal h []))

theorem send (input : Fits r u) (D : Ready r u S T) (L : Prepared r u S T z)
    (P : History r u t) (B : Bit r u bit)
    (G : Computes r u (fun x => List.ofFn ((S x).sigma (z x))))
    (Z : Computes r u (fun x => List.ofFn ((S x).seed (z x)))) :
    Computes r u (fun x => (S x).sendWire (T x) (bit x) (z x) (t x)) := by
  have F := HonestImplementationTreeSender.send₁ input L P
  have R := HonestImplementationTreeSender.root₁ input L (headPart input P D.widths.first)
  have X₀ := xorWords input R G
  have Y := publication (z := z) input D P G
  have A := early (z := z) input D L P B G Z
  have Q := late (z := z) input D L P B
  exact (dispatch input (sizeOfTrace input P) D.widths.first F X₀ Y A Q).output
    (fun _ => (formula ..).symm)

end

end OwfCommit.HonestImplementationSendWire
