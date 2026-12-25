import V19HonestProofReplies
import V19HonestProofVerify

/-! The receiver width of the selected tree agrees with the common schedule, so the leading-bit projection preserves both response functions. -/
namespace OwfCommit.V19HonestProofResponse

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
open V19HonestProofCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open V19HonestProofPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open V19HonestProofEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open V19HonestProofHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open V19HonestProofPublic (original root)
open V19HonestProofView (later)
open V19HonestProofCodec (Canonical)
open V19HonestProofStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open V19HonestProofGuard (Blueprint)
open V19PublicKey V19IndexedWireHash
open SharedCommitment (Copies)
open V19HonestProofShares (Sound localRead shareAt consistent batch decision)
open V19HonestProofSetup (Ready)
open V19HonestProofPrograms (Calendar)
open V19HonestProofSlots (slot position start)
open V19HonestProofShort (bit_eq)
open V19HonestProofRules (size_flag)
open V19HonestProofTraverse (Traversal)
open V19HonestProofReplies (response)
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

theorem normal {m d n : ℕ} (f : Bits m → Bits d) (h : V19Parameters.output m 0 < m)
    (target : Word → Word → Word) (mask : Word → Word → Bool)
    (θ : V19Parameters.Grid m (n+1)) :
    Aligned (V19Parameters.tree d θ h (Nat.zero_lt_succ _)) (V19Grid.normalCode f h target mask θ) := by
  unfold V19Grid.normalCode
  erw [reindex]
  let F := V19Parameters.tree d θ h (Nat.zero_lt_succ _)
  have no : F.ids.Nodup := Shape.v19_ids_nodup ..
  have same := V19Grid.clock_width_agreement (d := d) θ (V19Grid.firstVariant h) h
    (Nat.zero_lt_succ _)
  have eq (v : Bits (Reader.receiver (V19Grid.normalShape d n h)).width) :
      List.ofFn (V19Grid.prefixBits same.2.2.le v) = List.ofFn v := by
    rw [← V19HonestProofSplit.prefix_eq,List.take_of_length_le]
    rw [List.length_ofFn]
    exact same.2.2.ge
  constructor
  · intro v t m
    have E := V19HonestProofReplies.first_eq F no (V19Grid.prefixBits same.2.2.le v) t m
    rw [eq] at E
    exact E.symm
  · intro v _ t m
    have E := V19HonestProofReplies.second_eq F no (V19Grid.prefixBits same.2.2.le v) t m
    rw [eq] at E
    exact E.symm

theorem scheduled {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F)
    (f : FunctionFamily d) (m : ℕ) (h : V19Parameters.output m 0 < m)
    (i : Fin ((V19Grid.schedule K f).componentsPred m+1))
    (j : Fin ((V19Grid.schedule K f).repetitionsPred m+1)) :
    Aligned (V19Parameters.tree (d m) (V19Grid.thresholdAt K f m h i) h (Nat.zero_lt_succ _))
      ((V19Grid.schedule K f).tree m i j) :=
  V19Grid.threshold_induction K f m h i j (fun θ _ _ _ _ _ _ T =>
    Aligned (V19Parameters.tree (d m) θ h (Nat.zero_lt_succ _)) T)
    (fun θ => normal (f m) h (K.target m) V19Mask.bitHash θ)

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
  exact (V19HonestProofReplies.reply input G Z false P).output
    (fun x => ((K x).first ..).symm)

theorem second (input : Fits r u) (D : Source r u T) {z : ∀ x, Bits (d x)}
    (Z : Computes r u (fun x => List.ofFn (z x))) (P : History r u t)
    (f : ∀ x, (T x).First) (m : X → Message) :
    Computes r u (fun x => (T x).secondReply (z x) (f x) (t x) (m x)) := by
  obtain ⟨F,G,K⟩ := D.certificate
  exact (V19HonestProofReplies.reply input G Z true P).output
    (fun x => ((K x).second ..).symm)

end

end OwfCommit.V19HonestProofResponse
