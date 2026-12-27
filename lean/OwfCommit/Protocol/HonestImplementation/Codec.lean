import OwfCommit.Protocol.HonestImplementation.Headers

/-! Identify the public validators in every scheduled copy, across all threshold and repetition indices. -/
namespace OwfCommit.HonestImplementationCodec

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open NativeHonestTree (Shape guardedWire)

structure Canonical (F : Shape) {H : Primitives} {n a b s d : ℕ} (T : TreeCode H n a b s d) : Prop where
  first : ∀ f, T.firstEncode f = firstEncode (T.firstProof f)
  parse : ∀ w, (T.firstDecode w).map T.firstProof = firstDecode w
  read : ∀ f, T.firstRoot f = root n (T.firstProof f)
  wire : ∀ f, T.firstWire f = guardedWire a (F.validFirst f) (original f)
  second : ∀ t, T.secondEncode t = treeEncode t
  decode : ∀ f w, T.secondDecode f w = secondDecode (T.firstProof f) w
  trace : ∀ t, T.secondWire t = guardedWire b (F.validSecond t) (later t)

theorem reindex {F : Shape} {H : Primitives} {n a b s d a' b' : ℕ} (ea : a = a') (eb : b = b')
    (T : TreeCode H n a b s d) :
    Canonical F (ea ▸ eb ▸ T : TreeCode H n a' b' s d) ↔ Canonical F T := by
  subst a' b'
  rfl

theorem normal {m d n : ℕ} (f : Bits m → Bits d) (h : ThresholdParameters.output m 0 < m)
    (target : Word → Word → Word) (mask : Word → Word → Bool)
    (θ : ThresholdParameters.Grid m (n+1)) :
    Canonical (ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)) (ProtocolGrid.normalCode f h target mask θ) := by
  unfold ProtocolGrid.normalCode
  erw [reindex]
  refine ⟨fun _ => rfl,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  intro w
  change (firstDecode w).map id = _
  exact congrFun Option.map_id _

theorem scheduled {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (m : ℕ) (h : ThresholdParameters.output m 0 < m)
    (i : Fin ((ProtocolGrid.schedule K f).componentsPred m+1))
    (j : Fin ((ProtocolGrid.schedule K f).repetitionsPred m+1)) :
    Canonical (ThresholdParameters.tree (d m) (ProtocolGrid.thresholdAt K f m h i) h (Nat.zero_lt_succ _))
      ((ProtocolGrid.schedule K f).tree m i j) :=
  ProtocolGrid.threshold_induction K f m h i j (fun θ _ _ _ _ _ _ T =>
    Canonical (ThresholdParameters.tree (d m) θ h (Nat.zero_lt_succ _)) T)
    (fun θ => normal (f m) h (K.target m) ToeplitzMask.bitHash θ)

variable {H : Primitives} {n a b s d : ℕ} {T : TreeCode H n a b s d} {F : Shape} (C : Canonical F T)

include C in
theorem first_restore {w : Word} {f : T.First} (ok : T.firstDecode w = some f) :
    w = firstEncode (T.firstProof f) := by
  apply HonestImplementationInverse.first_iff.mp
  rw [← C.parse,ok]
  rfl

include C in
theorem second_restore {w : Word} {f : T.First} {t : Tree} (ok : T.secondDecode f w = some t) :
    FirstTree.ofTree t = T.firstProof f ∧ w = treeEncode t :=
  HonestImplementationInverse.second_iff.mp ((C.decode f w).symm.trans ok)

end OwfCommit.HonestImplementationCodec
