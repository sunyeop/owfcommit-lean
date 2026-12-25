import V19ResponderProofPath
import V19ResponderProofBounded
import V19ResponderProofSeal
import V19RecordProofChoose
import V19TargetProofPacked
import V19TargetProofSelect

/-! One uniform measured policy samples the fixed-input response using the decoded selector and a single fair tape. -/
namespace OwfCommit.V19ResponderProofUniform

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (bytes)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19ResponderProofData V19ResponderProofCompose
open V19ResponderProofOption (encode)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofDriver
open ClassicalInteraction NativeSenderOpening
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19RoutineProofScan (wrap project)
open GraphWire (frame)
open V19ResponderProofCodec (Codec)
open V19ResponderProofOption (byCode failed present)
set_option maxRecDepth 2400
open V19PrivateStopping (Active componentActive wire)
open V19BranchExecution (answerAt)
open V19KeyInjection (Tape)
open V19ResponderProofRoute (reply earlier arriving)
open V19ScheduledRecorder (choose)
open V19RecordProofCodec (Table)
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19FairTapeMachine (WidthCode)
open V19PooledInverterInstrument (Component)
open V19IndexedWireHash (Code)
set_option maxHeartbeats 1400000
attribute [local irreducible] V19Grid.schedule V19Abort.rule

open V19ResponderProofDispatch (codec lists)
open V19ResponderProofClock (Clock)
open V19ResponderProofSpace (Limits)
open V19ResponderProofPost (offset total later)
open V19ResponderProofRound (step mask arrive native)
open V19ResponderProofSequence (earlierSteps initial beginAt)
open V19ResponderProofLoop (Iterate)
open V19ResponderProofRange (frontRoom backRoom)
open V19PreKeyExecution (boundary)
open V19KeyInjection (inject Rest)
open V19ResponderProofController (Controller)
open V19ResponderProofClose (Output full ticks continued)
open V19ResponderProofPost (post postTime)
open V19ResponderProofMix (Feed)
open V19ResponderProofTrial (pairWidth)
open V19ResponderProofLaw (input)
open V19TargetProofTransport (Routine)
open V19KeyInjection (layout)
open V19TargetProofSchedule (Num)

open V19ResponderProofEngine (Engine budget period steps duration prepared run path copy pick)
open V19ResponderProofBounded (BoundedEngine)
open V19ResponderProofPath (Readout)
open V19ResponderProofPacked (coins)
open V19ResponderProofMass (padTo)
open V19ResponderProofSeal (closedPlan)
open V19ResponderProofBranch (Choose)
open V19RecordProofDriver (driver)
open V19RecordProofErase (Lists data projected)
open V19PooledInverterInstrument (Repetition)
open V19PooledInverterSynthesis (decode)
open V19FlowProofSpec (Specification)
open TwoPhaseCommitment (splitTape)
open private OwfCommit.V19FiniteGateCompiler.exponent from V19FiniteGateCompiler
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000


structure Uniform {X : Type} (r : X → ℕ) (u : X → Word)
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n p k : X → ℕ} {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
    {sign : X → Bool} {Q : ∀ x, V19PublicModel.Recorder I f (n x) (h x) (sign x)}
    (g : ∀ x, (Q x).circuit.Control → Word) (E : ∀ x, Engine (Q x) (p x) (k x)) : Prop where
  fit : Fits r u
  nCode : Num r u n
  memory : Num r u p
  width : Num r u k
  start : Num r u (fun x => (E x).start)
  period : Num r u (fun x => V19ResponderProofEngine.period (E x))
  sendTime : Num r u (fun x => (E x).operations.sendTime)
  finish : Num r u (fun x => (E x).finish)
  setup : Serves r u (fun x => (E x).setup) (fun x => (E x).start) (fun _ _ => [])

  active : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
    (c : ∀ y, Component I f (n (a y))) (j : ∀ y, Repetition I f (n (a y))),
    Access r u s v a → Num s v (fun y => (c y).val) → Num s v (fun y => (j y).val) →
    Controller s v I f (fun y => n (a y)) (fun y => (Q (a y)).W)
      (fun y => g (a y)) (fun y => driver (Q (a y)) (c y) (E (a y)).operations) ∧
    Readout s v I f (fun y => n (a y)) (fun y => (E (a y)).finish) (fun y => g (a y))
      (fun y => (E (a y)).terminal (c y) (j y))

variable {X : Type} {r n p k w : X → ℕ} {u : X → Word}
  {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {sign : X → Bool} {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
  {Q : ∀ x, V19PublicModel.Recorder I f (n x) (h x) (sign x)}
  {g : ∀ x, (Q x).circuit.Control → Word} {E : ∀ x, Engine (Q x) (p x) (k x)}
  (H : Uniform r u g E)

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f

include H

theorem Uniform.pull {Y : Type} {s : Y → ℕ} {v : Y → Word} {a : Y → X}
    (G : Access r u s v a) : Uniform s v (fun i => g (a i)) (fun i => E (a i)) where
  fit := G.fit
  nCode := G.get H.nCode
  memory := G.get H.memory
  width := G.get H.width
  start := G.get H.start
  period := G.get H.period
  sendTime := G.get H.sendTime
  finish := G.get H.finish
  setup := H.setup.pull G
  active _ c j A := H.active _ c j (G.trans A)

variable {v : ℕ → ℕ} {feed : Feed I v} {arg : ∀ x, Bits (v (n x))}
    (hf : Secure f) (C : Code I) (W : WidthCode d)
    (ok : Routine (a := v) (b := F.width) (v := input I) feed)
    (V : Computes r u (fun x => List.ofFn (arg x)))

abbrev supplied (I : Index F) (feed : Feed I v) (n : ℕ) (arg : Bits (v n)) : Choose F n :=
  fun x => I.wire.read n (feed n arg x)

include C W in
theorem counts : Num r u (fun x => budget (E x)) :=
  plus H.fit H.start (plus H.fit (times H.fit (V19HonestProofPrograms.build f C W H.fit H.nCode).total
    H.period) H.finish)

section
variable (hw : ∀ x, (Q x).W = 2^w x)
    {c : ∀ x, Component I f (n x)} {j : ∀ x, Repetition I f (n x)}
    {z : ∀ x, Tape (V19Grid.schedule I.wire f) (n x)}
    {l : ∀ x, Bits (w x)}
    (B : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (j x).val))
    (Z : Computes r u (fun x => List.ofFn (z x)))
    (L : Num r u (fun x => (PermutationDecoder.binary _ (l x)).val))
include hf C W V ok hw B J Z L

theorem pathServes :
    Serves r u (fun x => path (E x) (hw x) (supplied I feed (n x) (arg x))
      (c x) (j x) (z x) (l x)) (fun x => duration (E x) (c x) (j x))
      (fun _ => V19FlowProofSpec.record) := by
  let i := fun x => copy I f (n x) (c x) (j x)
  let m := fun x => projected (Q x) (c x) (data (Q x) (c x)).initial
  obtain ⟨G,T⟩ := H.active id c j (Access.same H.fit) B J
  have num := V19TargetProofSelect.component f C W (c := c) (j := j) H.fit H.nCode B J
  have width := (V19HashProofEval.widths C H.fit H.nCode).2.1
  have copies := (V19HonestProofPrograms.build f C W H.fit H.nCode).count
  have M := V19RecordProofChoose.initial f Q c H.fit copies G.slotsCode width

  have D := V19ResponderProofPath.complete (m := m) (i := i) (c := c) (z := z)
    (l := fun x => PermutationDecoder.binary _ (l x)) (feed := feed) (arg := arg) (w := w)
    G hw hf C W B num (fun x => V19ResponderProofEngine.fits I f (n x) (h x) (i x))
    Z L V ok T M
  apply V19ResponderProofOption.replace D _ (fun _ => rfl)
  intro x
  have eq : pick (hw x) = V19ScheduledRecorder.choose (W := (Q x).W) I f (n x) :=
    V19TargetProofRetag.choose_eq I f (n x) (hw x)
  simp only [path,eq]
  rfl

theorem preparedServes :
    Serves r u (fun x => prepared (E x) (hw x) (supplied I feed (n x) (arg x))
      (c x) (j x) (z x) (l x)) (fun x => budget (E x)) (fun _ => V19FlowProofSpec.record) := by
  let plan := fun x => path (E x) (hw x) (supplied I feed (n x) (arg x)) (c x) (j x) (z x) (l x)
  let time := fun x => duration (E x) (c x) (j x)
  have P := pathServes (c := c) (j := j) (z := z) (l := l) (arg := arg) (feed := feed)
    H hf C W ok V hw B J Z L
  have num := V19TargetProofSelect.component f C W (c := c) (j := j) H.fit H.nCode B J
  have T : Num r u time := V19TargetProofTimes.time f C W
    (i := fun x => copy I f (n x) (c x) (j x)) H.fit H.nCode num H.period H.sendTime H.finish
  have padded : Serves r u (fun x => padTo (plan x) (time x))
      (fun x => steps (E x)) (fun _ => V19FlowProofSpec.record) := by
    have eq (x) : steps (E x) = time x + (steps (E x)-time x) :=
      (Nat.add_sub_of_le (V19ResponderProofEngine.duration_le (E x) (c x) (j x))).symm
    refine V19ResponderProofOption.replace (m := fun x => time x + (steps (E x)-time x))
      (Q := fun x => padTo (plan x) (time x)) ?_ (fun _ => rfl) eq
    apply thenDo (fun _ => V19ResponderProofLocal.constant) P H.width T
    intro Y s v p h G _ _ acc
    exact fixed (v := fun y => (plan (p y)).output (h y)) acc
  apply thenDo (fun x _ => padTo (plan x) (time x)) H.setup H.width H.start
  intro Y s v p h G _ _ _
  exact padded.pull G
end

variable (m : ℕ) (hw : ∀ x, (Q x).W =
  2^OwfCommit.V19FiniteGateCompiler.exponent (I := I) (f := f) (n x) m)

include hf C W V ok hw

theorem serves {b : ∀ x, Bits (V19TargetProofPacked.total I f m (n x))}
    (U : Computes r u (fun x => List.ofFn (b x))) :
    Serves r u (fun x => V19ResponderProofEngine.run (E x) (hw x)
      (supplied I feed (n x) (arg x)) (b x)) (fun x => budget (E x))
      (fun _ => V19FlowProofSpec.record) := by
  let pieces := fun x => V19TargetProofPacked.fields I f m (n x) (b x)
  let t := fun x => (pieces x).1
  let o := fun x => decode I f (n x) (t x)
  obtain ⟨P,Z,_,L⟩ := V19TargetProofPacked.parse f C W m (t := b) H.fit H.nCode U
  have flag := (V19TargetProofSelect.decode f C W (t := t) H.fit H.nCode P).1
  apply V19ResponderProofOption.servesFlag (o := o) flag
  · intro Y s v a e G eq
    let c := fun y => (e y).1
    let j := fun y => (e y).2
    obtain ⟨B,J,_⟩ := V19TargetProofSelect.selected f C W (t := fun y => t (a y))
      (c := c) (j := j) G.fit (G.get H.nCode) (G.get P) eq
    have good := preparedServes (c := c) (j := j) (z := fun y => (pieces (a y)).2.1)
      (l := fun y => (pieces (a y)).2.2) (arg := fun y => arg (a y)) (feed := feed)
      (H.pull G) hf C W ok (G.get V) (fun y => hw (a y)) B J (G.get Z) (G.get L)

    apply V19ResponderProofOption.replace good _ (fun _ => rfl)
    intro y
    have sel := eq y
    simp only [o,t,pieces,V19TargetProofPacked.fields] at sel
    simp only [V19ResponderProofEngine.run,sel,Option.elim_some]
    rfl
  · intro Y s v a G eq
    have D := (V19HashProofEval.widths C G.fit (G.get H.nCode)).2.1
    have zero := V19TargetProofPairing.skip (d := fun y => 2^p (a y))
      (k := fun y => k (a y)) (m := fun y => budget (E (a y))) G.fit (plus G.fit D D)
    apply V19ResponderProofOption.replace zero _ (fun _ => rfl)
    intro y
    have sel := eq y
    simp only [o,t,pieces,V19TargetProofPacked.fields] at sel
    simp only [V19ResponderProofEngine.run,sel,Option.elim_none]

theorem spec (scale : Num r u r) (safe : ∀ x, BoundedEngine (E x)) :
    Specification r u (fun x => budget (E x))
      (fun x b => closedPlan (V19ResponderProofEngine.run (E x) (hw x)
        (supplied I feed (n x) (arg x)) b) (budget (E x))) := by
  have width := (V19HashProofEval.widths C H.fit H.nCode).2.1
  refine V19ResponderProofSeal.spec
    (P := fun x b => V19ResponderProofEngine.run (E x) (hw x)
      (supplied I feed (n x) (arg x)) b)
    H.fit scale H.memory H.width (counts H C W) (V19TargetProofPacked.coins f C W m H.fit H.nCode)
    (plus H.fit width width)
    (fun x b => V19ResponderProofBounded.bounded (safe x) (hw x) _ b) ?_
  intro Y s z a b G U
  exact serves (arg := fun i => arg (a i)) (feed := feed) (b := b) (H.pull G) hf C W ok
    (G.get V) m (fun y => hw (a y)) U


end
end OwfCommit.V19ResponderProofUniform

