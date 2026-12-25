import V19HonestProofActions

/-! Transport all six actions through the two clock casts and the common tape bound. -/
namespace OwfCommit.V19HonestProofAdapt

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def read {m w n s : ℕ} (F : Shape)
    (le : (sender (sourceCode m w) F (n+1)).width ≤ s) (z : Bits s) : Draw n :=
  Draw.read (program (sourceCode m w) F n) (V19Grid.prefixBits le z)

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
    (θ : V19Parameters.Grid m (n+1)) :
    Aligned m (inputWidth m d) (V19Parameters.tree d θ h (Nat.zero_lt_succ _))
      (V19Grid.normalCode f h target mask θ) := by
  unfold V19Grid.normalCode
  erw [reindex]
  let F := V19Parameters.tree d θ h (Nat.zero_lt_succ _)
  let P := program (sourceCode m (inputWidth m d)) F n
  let H := NativeTreeProtocol.primitives (V19Parameters.image f) target mask
  let W := V19Grid.prefixBits (V19Grid.senderWidth_le d n h θ)
  refine ⟨V19Grid.senderWidth_le d n h θ,rfl,Shape.v19_ids_nodup ..,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,?_,fun _ _ _ => rfl,?_⟩
  · exact fun z a t => Draw.send₂_eq (Draw.read P (W z)) H a t
  · exact fun z a t => Draw.open₂_eq H P (W z) a t

theorem scheduled {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F)
    (f : FunctionFamily d) (m : ℕ) (h : output m 0 < m)
    (i : Fin ((V19Grid.schedule K f).componentsPred m+1))
    (j : Fin ((V19Grid.schedule K f).repetitionsPred m+1)) :
    Aligned m (inputWidth m (d m)) (selected K f h i)
      ((V19Grid.schedule K f).tree m i j) :=
  V19Grid.threshold_induction K f m h i j (fun θ _ _ _ _ _ _ T =>
    Aligned m (inputWidth m (d m)) (V19Parameters.tree (d m) θ h (Nat.zero_lt_succ _)) T)
    (fun θ => normal (f m) h (K.target m) V19Mask.bitHash θ)

end

end OwfCommit.V19HonestProofAdapt
