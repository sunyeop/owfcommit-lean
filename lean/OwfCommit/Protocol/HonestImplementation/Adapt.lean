import OwfCommit.Protocol.HonestImplementation.Actions

/-! Transport all six actions through the two clock casts and the common tape bound. -/
namespace OwfCommit.HonestImplementationAdapt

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def read {m w n s : ℕ} (F : Shape)
    (le : (sender (sourceCode m w) F (n+1)).width ≤ s) (z : Bits s) : Draw n :=
  Draw.read (program (sourceCode m w) F n) (ProtocolGrid.prefixBits le z)

structure Aligned {n a b s d : ℕ} (m w : ℕ) (F : Shape) {H : Primitives}
    (T : TreeCode H n a b s d) : Prop where
  le : (sender (sourceCode m w) F (n+1)).width ≤ s
  zero : top F = 0
  valid : F.ids.Nodup
  send₁ : ∀ z t, T.firstSend z t = (read (m := m) (w := w) (n := n) F le z).send₁ H t
  root₁ : ∀ z t, T.firstPrivate z t = (read (m := m) (w := w) (n := n) F le z).root₁ H t
  open₁ : ∀ z t, T.firstOpen z t = (read (m := m) (w := w) (n := n) F le z).open₁ H t
  send₂ : ∀ z f t, T.secondSend z f t =
    (read (m := m) (w := w) (n := n) F le z).send₂ H (T.firstProof f) t
  root₂ : ∀ z f t, T.secondPrivate z f t =
    (read (m := m) (w := w) (n := n) F le z).root₂ H (T.firstProof f) t
  open₂ : ∀ z f t, T.secondOpen z f t =
    (read (m := m) (w := w) (n := n) F le z).open₂ H (T.firstProof f) t

theorem reindex {F : Shape} {H : Primitives} {m w n a b s d a' b' : ℕ} (ea : a = a') (eb : b = b')
    (T : TreeCode H n a b s d) :
    Aligned m w F (ea ▸ eb ▸ T : TreeCode H n a' b' s d) ↔ Aligned m w F T := by
  subst a' b'
  rfl

theorem normal {m d n : ℕ} (f : Bits m → Bits d) (h : output m 0 < m)
    (target : Word → Word → Word) (mask : Word → Word → Bool)
    (θ : ThresholdParameters.Grid m (n+1)) :
    Aligned m (inputWidth m d) (ThresholdParameters.tree d θ h (Nat.zero_lt_succ _))
      (ProtocolGrid.normalCode f h target mask θ) := by
  unfold ProtocolGrid.normalCode
  erw [reindex]
  let F := ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)
  let P := program (sourceCode m (inputWidth m d)) F n
  let H := NativeTreeProtocol.primitives (ThresholdParameters.image f) target mask
  let W := ProtocolGrid.prefixBits (ProtocolGrid.senderWidth_le d n h θ)
  refine ⟨ProtocolGrid.senderWidth_le d n h θ,rfl,Shape.thresholdTree_ids_nodup ..,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,?_,fun _ _ _ => rfl,?_⟩
  · exact fun z a t => Draw.send₂_eq (Draw.read P (W z)) H a t
  · exact fun z a t => Draw.open₂_eq H P (W z) a t

theorem scheduled {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (m : ℕ) (h : output m 0 < m)
    (i : Fin ((ProtocolGrid.schedule K f).componentsPred m+1))
    (j : Fin ((ProtocolGrid.schedule K f).repetitionsPred m+1)) :
    Aligned m (inputWidth m (d m)) (selected K f h i)
      ((ProtocolGrid.schedule K f).tree m i j) :=
  ProtocolGrid.threshold_induction K f m h i j (fun θ _ _ _ _ _ _ T =>
    Aligned m (inputWidth m (d m)) (ThresholdParameters.tree (d m) θ h (Nat.zero_lt_succ _)) T)
    (fun θ => normal (f m) h (K.target m) ToeplitzMask.bitHash θ)

end

end OwfCommit.HonestImplementationAdapt
