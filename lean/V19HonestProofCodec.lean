import V19HonestProofHeaders

/-! Identify the public validators in every scheduled copy, across all threshold and repetition indices. -/
namespace OwfCommit.V19HonestProofCodec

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

theorem normal {m d n : ℕ} (f : Bits m → Bits d) (h : V19Parameters.output m 0 < m)
    (target : Word → Word → Word) (mask : Word → Word → Bool)
    (θ : V19Parameters.Grid m (n+1)) :
    Canonical (V19Parameters.tree d θ h (Nat.zero_lt_succ _)) (V19Grid.normalCode f h target mask θ) := by
  unfold V19Grid.normalCode
  erw [reindex]
  refine ⟨fun _ => rfl,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  intro w
  change (firstDecode w).map id = _
  exact congrFun Option.map_id _

theorem scheduled {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F)
    (f : FunctionFamily d) (m : ℕ) (h : V19Parameters.output m 0 < m)
    (i : Fin ((V19Grid.schedule K f).componentsPred m+1))
    (j : Fin ((V19Grid.schedule K f).repetitionsPred m+1)) :
    Canonical (V19Parameters.tree (d m) (V19Grid.thresholdAt K f m h i) h (Nat.zero_lt_succ _))
      ((V19Grid.schedule K f).tree m i j) :=
  V19Grid.threshold_induction K f m h i j (fun θ _ _ _ _ _ _ T =>
    Canonical (V19Parameters.tree (d m) θ h (Nat.zero_lt_succ _)) T)
    (fun θ => normal (f m) h (K.target m) V19Mask.bitHash θ)

variable {H : Primitives} {n a b s d : ℕ} {T : TreeCode H n a b s d} {F : Shape} (C : Canonical F T)

include C in
theorem first_restore {w : Word} {f : T.First} (ok : T.firstDecode w = some f) :
    w = firstEncode (T.firstProof f) := by
  apply V19HonestProofInverse.first_iff.mp
  rw [← C.parse,ok]
  rfl

include C in
theorem second_restore {w : Word} {f : T.First} {t : Tree} (ok : T.secondDecode f w = some t) :
    FirstTree.ofTree t = T.firstProof f ∧ w = treeEncode t :=
  V19HonestProofInverse.second_iff.mp ((C.decode f w).symm.trans ok)

end OwfCommit.V19HonestProofCodec
