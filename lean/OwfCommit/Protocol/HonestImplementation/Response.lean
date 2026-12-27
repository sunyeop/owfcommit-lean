import OwfCommit.Protocol.HonestImplementation.Replies
import OwfCommit.Protocol.HonestImplementation.Verify

/-! The receiver width of the selected tree agrees with the common schedule, so the leading-bit projection preserves both response functions. -/
namespace OwfCommit.HonestImplementationResponse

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
open HonestImplementationCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open HonestImplementationPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open HonestImplementationEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open HonestImplementationHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open HonestImplementationPublic (original root)
open HonestImplementationView (later)
open HonestImplementationCodec (Canonical)
open HonestImplementationStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open HonestImplementationGuard (Blueprint)
open PublicHashKey IndexedWireHash
open SharedCommitment (Copies)
open HonestImplementationShares (Sound localRead shareAt consistent batch decision)
open HonestImplementationSetup (Ready)
open HonestImplementationPrograms (Calendar)
open HonestImplementationSlots (slot position start)
open HonestImplementationShort (bit_eq)
open HonestImplementationRules (size_flag)
open HonestImplementationTraverse (Traversal)
open HonestImplementationReplies (response)
open NativeTape (Reader)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Aligned (F : Shape) {H : Primitives} {n a b s d : ℕ} (T : TreeCode H n a b s d) : Prop where
  first : ∀ v t m, T.firstReply v t m = response F (List.ofFn v) false t
  second : ∀ v f t m, T.secondReply v f t m = response F (List.ofFn v) true t

theorem reindex {F : Shape} {H : Primitives} {n a b s d a' b' : ℕ} (ea : a = a') (eb : b = b')
    (T : TreeCode H n a b s d) :
    Aligned F (ea ▸ eb ▸ T : TreeCode H n a' b' s d) ↔ Aligned F T := by
  subst a' b'
  rfl

theorem normal {m d n : ℕ} (f : Bits m → Bits d) (h : ThresholdParameters.output m 0 < m)
    (target : Word → Word → Word) (mask : Word → Word → Bool)
    (θ : ThresholdParameters.Grid m (n+1)) :
    Aligned (ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)) (ProtocolGrid.normalCode f h target mask θ) := by
  unfold ProtocolGrid.normalCode
  erw [reindex]
  let F := ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)
  have no : F.ids.Nodup := Shape.thresholdTree_ids_nodup ..
  have same := ProtocolGrid.clock_width_agreement (d := d) θ (ProtocolGrid.firstVariant h) h
    (Nat.zero_lt_succ _)
  have eq (v : Bits (Reader.receiver (ProtocolGrid.normalShape d n h)).width) :
      List.ofFn (ProtocolGrid.prefixBits same.2.2.le v) = List.ofFn v := by
    rw [← HonestImplementationSplit.prefix_eq,List.take_of_length_le]
    rw [List.length_ofFn]
    exact same.2.2.ge
  constructor
  · intro v t m
    have E := HonestImplementationReplies.first_eq F no (ProtocolGrid.prefixBits same.2.2.le v) t m
    rw [eq] at E
    exact E.symm
  · intro v _ t m
    have E := HonestImplementationReplies.second_eq F no (ProtocolGrid.prefixBits same.2.2.le v) t m
    rw [eq] at E
    exact E.symm

theorem scheduled {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (m : ℕ) (h : ThresholdParameters.output m 0 < m)
    (i : Fin ((ProtocolGrid.schedule K f).componentsPred m+1))
    (j : Fin ((ProtocolGrid.schedule K f).repetitionsPred m+1)) :
    Aligned (ThresholdParameters.tree (d m) (ProtocolGrid.thresholdAt K f m h i) h (Nat.zero_lt_succ _))
      ((ProtocolGrid.schedule K f).tree m i j) :=
  ProtocolGrid.threshold_induction K f m h i j (fun θ _ _ _ _ _ _ T =>
    Aligned (ThresholdParameters.tree (d m) θ h (Nat.zero_lt_succ _)) T)
    (fun θ => normal (f m) h (K.target m) ToeplitzMask.bitHash θ)

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}

structure Source (r : X → ℕ) (u : X → Word)
    (T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)) : Prop where
  certificate : ∃ F, Traversal r u F ∧ ∀ x, Aligned (F x) (T x)

theorem Source.sub (D : Source r u T) {Y : Type} (p : Y → X) :
    Source (fun y => r (p y)) (fun y => u (p y)) (fun y => T (p y)) := by
  obtain ⟨F,G,K⟩ := D.certificate
  exact ⟨_,G.sub p (identity _ _),fun y => K (p y)⟩

theorem first (input : Fits r u) (D : Source r u T) {z : ∀ x, Bits (d x)}
    (Z : Computes r u (fun x => List.ofFn (z x))) (P : History r u t) (m : X → Message) :
    Computes r u (fun x => (T x).firstReply (z x) (t x) (m x)) := by
  obtain ⟨F,G,K⟩ := D.certificate
  exact (HonestImplementationReplies.reply input G Z false P).output
    (fun x => ((K x).first ..).symm)

theorem second (input : Fits r u) (D : Source r u T) {z : ∀ x, Bits (d x)}
    (Z : Computes r u (fun x => List.ofFn (z x))) (P : History r u t)
    (f : ∀ x, (T x).First) (m : X → Message) :
    Computes r u (fun x => (T x).secondReply (z x) (f x) (t x) (m x)) := by
  obtain ⟨F,G,K⟩ := D.certificate
  exact (HonestImplementationReplies.reply input G Z true P).output
    (fun x => ((K x).second ..).symm)

end

end OwfCommit.HonestImplementationResponse
