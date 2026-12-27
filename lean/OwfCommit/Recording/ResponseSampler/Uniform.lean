import OwfCommit.Recording.ResponseSampler.Path
import OwfCommit.Recording.ResponseSampler.Bounded
import OwfCommit.Recording.ResponseSampler.Seal
import OwfCommit.Recording.Controller.Choose
import OwfCommit.Hashing.TargetReduction.Packed
import OwfCommit.Hashing.TargetReduction.Select

/-! One uniform measured policy samples the fixed-input response using the decoded selector and a single fair tape. -/
namespace OwfCommit.ResponseSamplerUniform

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (bytes)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerData ResponseSamplerCompose
open ResponseSamplerOption (encode)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerDriver
open ClassicalInteraction NativeSenderOpening
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open WordAlgorithmScan (wrap project)
open GraphWire (frame)
open ResponseSamplerCodec (Codec)
open ResponseSamplerOption (byCode failed present)
set_option maxRecDepth 2400
open PrivateStopping (Active componentActive wire)
open BranchExecution (answerAt)
open KeyInjection (Tape)
open ResponseSamplerRoute (reply earlier arriving)
open PreKeyRecorder (choose)
open RecorderControllerCodec (Table)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open FairTapeMachine (WidthCode)
open PooledInverterInstrument (Component)
open IndexedWireHash (Code)
set_option maxHeartbeats 1400000
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

open ResponseSamplerDispatch (codec lists)
open ResponseSamplerClock (Clock)
open ResponseSamplerSpace (Limits)
open ResponseSamplerPost (offset total later)
open ResponseSamplerRound (step mask arrive native)
open ResponseSamplerSequence (earlierSteps initial beginAt)
open ResponseSamplerLoop (Iterate)
open ResponseSamplerRange (frontRoom backRoom)
open PreKeyExecution (boundary)
open KeyInjection (inject Rest)
open ResponseSamplerController (Controller)
open ResponseSamplerClose (Output full ticks continued)
open ResponseSamplerPost (post postTime)
open ResponseSamplerMix (Feed)
open ResponseSamplerTrial (pairWidth)
open ResponseSamplerLaw (input)
open TargetReductionTransport (Routine)
open KeyInjection (layout)
open TargetReductionSchedule (Num)

open ResponseSamplerEngine (Engine budget period steps duration prepared run path copy pick)
open ResponseSamplerBounded (BoundedEngine)
open ResponseSamplerPath (Readout)
open ResponseSamplerPacked (coins)
open ResponseSamplerMass (padTo)
open ResponseSamplerSeal (closedPlan)
open ResponseSamplerBranch (Choose)
open RecorderControllerDriver (driver)
open RecorderControllerErase (Lists data projected)
open PooledInverterInstrument (Repetition)
open PooledInverterSynthesis (decode)
open MeasuredProgramSpec (Specification)
open TwoPhaseCommitment (splitTape)
open private OwfCommit.FiniteGateCompiler.exponent from OwfCommit.Circuits.Gates.FiniteGateCompiler
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000


structure Uniform {X : Type} (r : X → ℕ) (u : X → Word)
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n p k : X → ℕ} {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
    {sign : X → Bool} {Q : ∀ x, PublicModel.Recorder I f (n x) (h x) (sign x)}
    (g : ∀ x, (Q x).circuit.Control → Word) (E : ∀ x, Engine (Q x) (p x) (k x)) : Prop where
  fit : Fits r u
  nCode : Num r u n
  memory : Num r u p
  width : Num r u k
  start : Num r u (fun x => (E x).start)
  period : Num r u (fun x => ResponseSamplerEngine.period (E x))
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
  {sign : X → Bool} {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  {Q : ∀ x, PublicModel.Recorder I f (n x) (h x) (sign x)}
  {g : ∀ x, (Q x).circuit.Control → Word} {E : ∀ x, Engine (Q x) (p x) (k x)}
  (H : Uniform r u g E)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f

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
  plus H.fit H.start (plus H.fit (times H.fit (HonestImplementationPrograms.build f C W H.fit H.nCode).total
    H.period) H.finish)

section
variable (hw : ∀ x, (Q x).W = 2^w x)
    {c : ∀ x, Component I f (n x)} {j : ∀ x, Repetition I f (n x)}
    {z : ∀ x, Tape (ProtocolGrid.schedule I.wire f) (n x)}
    {l : ∀ x, Bits (w x)}
    (B : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (j x).val))
    (Z : Computes r u (fun x => List.ofFn (z x)))
    (L : Num r u (fun x => (PermutationDecoder.binary _ (l x)).val))
include hf C W V ok hw B J Z L

theorem pathServes :
    Serves r u (fun x => path (E x) (hw x) (supplied I feed (n x) (arg x))
      (c x) (j x) (z x) (l x)) (fun x => duration (E x) (c x) (j x))
      (fun _ => MeasuredProgramSpec.record) := by
  let i := fun x => copy I f (n x) (c x) (j x)
  let m := fun x => projected (Q x) (c x) (data (Q x) (c x)).initial
  obtain ⟨G,T⟩ := H.active id c j (Access.same H.fit) B J
  have num := TargetReductionSelect.component f C W (c := c) (j := j) H.fit H.nCode B J
  have width := (IndexedHashCircuitEval.widths C H.fit H.nCode).2.1
  have copies := (HonestImplementationPrograms.build f C W H.fit H.nCode).count
  have M := RecorderControllerChoose.initial f Q c H.fit copies G.slotsCode width

  have D := ResponseSamplerPath.complete (m := m) (i := i) (c := c) (z := z)
    (l := fun x => PermutationDecoder.binary _ (l x)) (feed := feed) (arg := arg) (w := w)
    G hw hf C W B num (fun x => ResponseSamplerEngine.fits I f (n x) (h x) (i x))
    Z L V ok T M
  apply ResponseSamplerOption.replace D _ (fun _ => rfl)
  intro x
  have eq : pick (hw x) = PreKeyRecorder.choose (W := (Q x).W) I f (n x) :=
    TargetReductionRetag.choose_eq I f (n x) (hw x)
  simp only [path,eq]
  rfl

theorem preparedServes :
    Serves r u (fun x => prepared (E x) (hw x) (supplied I feed (n x) (arg x))
      (c x) (j x) (z x) (l x)) (fun x => budget (E x)) (fun _ => MeasuredProgramSpec.record) := by
  let plan := fun x => path (E x) (hw x) (supplied I feed (n x) (arg x)) (c x) (j x) (z x) (l x)
  let time := fun x => duration (E x) (c x) (j x)
  have P := pathServes (c := c) (j := j) (z := z) (l := l) (arg := arg) (feed := feed)
    H hf C W ok V hw B J Z L
  have num := TargetReductionSelect.component f C W (c := c) (j := j) H.fit H.nCode B J
  have T : Num r u time := TargetReductionTimes.time f C W
    (i := fun x => copy I f (n x) (c x) (j x)) H.fit H.nCode num H.period H.sendTime H.finish
  have padded : Serves r u (fun x => padTo (plan x) (time x))
      (fun x => steps (E x)) (fun _ => MeasuredProgramSpec.record) := by
    have eq (x) : steps (E x) = time x + (steps (E x)-time x) :=
      (Nat.add_sub_of_le (ResponseSamplerEngine.duration_le (E x) (c x) (j x))).symm
    refine ResponseSamplerOption.replace (m := fun x => time x + (steps (E x)-time x))
      (Q := fun x => padTo (plan x) (time x)) ?_ (fun _ => rfl) eq
    apply thenDo (fun _ => ResponseSamplerLocal.constant) P H.width T
    intro Y s v p h G _ _ acc
    exact fixed (v := fun y => (plan (p y)).output (h y)) acc
  apply thenDo (fun x _ => padTo (plan x) (time x)) H.setup H.width H.start
  intro Y s v p h G _ _ _
  exact padded.pull G
end

variable (m : ℕ) (hw : ∀ x, (Q x).W =
  2^OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) (n x) m)

include hf C W V ok hw

theorem serves {b : ∀ x, Bits (TargetReductionPacked.total I f m (n x))}
    (U : Computes r u (fun x => List.ofFn (b x))) :
    Serves r u (fun x => ResponseSamplerEngine.run (E x) (hw x)
      (supplied I feed (n x) (arg x)) (b x)) (fun x => budget (E x))
      (fun _ => MeasuredProgramSpec.record) := by
  let pieces := fun x => TargetReductionPacked.fields I f m (n x) (b x)
  let t := fun x => (pieces x).1
  let o := fun x => decode I f (n x) (t x)
  obtain ⟨P,Z,_,L⟩ := TargetReductionPacked.parse f C W m (t := b) H.fit H.nCode U
  have flag := (TargetReductionSelect.decode f C W (t := t) H.fit H.nCode P).1
  apply ResponseSamplerOption.servesFlag (o := o) flag
  · intro Y s v a e G eq
    let c := fun y => (e y).1
    let j := fun y => (e y).2
    obtain ⟨B,J,_⟩ := TargetReductionSelect.selected f C W (t := fun y => t (a y))
      (c := c) (j := j) G.fit (G.get H.nCode) (G.get P) eq
    have good := preparedServes (c := c) (j := j) (z := fun y => (pieces (a y)).2.1)
      (l := fun y => (pieces (a y)).2.2) (arg := fun y => arg (a y)) (feed := feed)
      (H.pull G) hf C W ok (G.get V) (fun y => hw (a y)) B J (G.get Z) (G.get L)

    apply ResponseSamplerOption.replace good _ (fun _ => rfl)
    intro y
    have sel := eq y
    simp only [o,t,pieces,TargetReductionPacked.fields] at sel
    simp only [ResponseSamplerEngine.run,sel,Option.elim_some]
    rfl
  · intro Y s v a G eq
    have D := (IndexedHashCircuitEval.widths C G.fit (G.get H.nCode)).2.1
    have zero := TargetReductionPairing.skip (d := fun y => 2^p (a y))
      (k := fun y => k (a y)) (m := fun y => budget (E (a y))) G.fit (plus G.fit D D)
    apply ResponseSamplerOption.replace zero _ (fun _ => rfl)
    intro y
    have sel := eq y
    simp only [o,t,pieces,TargetReductionPacked.fields] at sel
    simp only [ResponseSamplerEngine.run,sel,Option.elim_none]

theorem spec (scale : Num r u r) (safe : ∀ x, BoundedEngine (E x)) :
    Specification r u (fun x => budget (E x))
      (fun x b => closedPlan (ResponseSamplerEngine.run (E x) (hw x)
        (supplied I feed (n x) (arg x)) b) (budget (E x))) := by
  have width := (IndexedHashCircuitEval.widths C H.fit H.nCode).2.1
  refine ResponseSamplerSeal.spec
    (P := fun x b => ResponseSamplerEngine.run (E x) (hw x)
      (supplied I feed (n x) (arg x)) b)
    H.fit scale H.memory H.width (counts H C W) (TargetReductionPacked.coins f C W m H.fit H.nCode)
    (plus H.fit width width)
    (fun x b => ResponseSamplerBounded.bounded (safe x) (hw x) _ b) ?_
  intro Y s z a b G U
  exact serves (arg := fun i => arg (a i)) (feed := feed) (b := b) (H.pull G) hf C W ok
    (G.get V) m (fun y => hw (a y)) U


end
end OwfCommit.ResponseSamplerUniform
