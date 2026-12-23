import V19FixedCHVBudget
import V19MeasuredExtraction
import V19RootScheduledLoss
import V19RootScheduledOpening
import V19ApproximateInverter

/-! Compile the public fixed-accuracy reduction from the measured
challenge law of each copy. The public schedule fixes the recorder,
the fingerprint width, the collision experiment and all repair charges. -/
namespace OwfCommit.V19MeasuredCHVFamily

open NativeSenderOpening ProverInstruments V19PublicKey Filter
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19PublicModel.Protocol OwfCommit.V19PublicModel.allocation
  OwfCommit.V19PublicModel.copy from V19PublicModel
open private OwfCommit.V19FiniteGateCompiler.normal OwfCommit.V19FiniteGateCompiler.N
  OwfCommit.V19FiniteGateCompiler.exponent from V19FiniteGateCompiler

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} {B : SenderSemantics} {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+}

private abbrev grid (I : Index F) (f : FunctionFamily d) := V19Grid.schedule I.wire f
private abbrev Component (n : ℕ) := Fin ((grid I f).componentsPred n + 1)
private abbrev Repetition (n : ℕ) := Fin ((grid I f).repetitionsPred n + 1)

abbrev width (d : ℕ → ℕ) (a : ℕ) (C : ℕ → ℕ+) (n : ℕ) : ℕ :=
  V19HeavyPooledBudget.bits (d := d) n (a+2) (C n)

def gain (d : ℕ → ℕ) (a : ℕ) (C : ℕ → ℕ+) (n : ℕ) : ℝ :=
  (inversePower n a / 2)^2 / V19HeavyPooledCHV.denominator (d := d) n (C n) -
    V19HeavyPooledCHV.fingerprintLoss (width d a C n)

/-- Each copy supplies its measured law on the original OWF challenge
and its inversion guarantee at the one fixed public accuracy. -/
structure Family (I : Index F) (f : FunctionFamily d) (sign : Bool) (k a : ℕ) (C : ℕ → ℕ+) where
  sender : ∀ n h, V19RootScheduledSetup.Parameters I f n h sign k
  readAt : ∀ n, (grid I f).normal n = true → V19HeavyPooledInversion.Local I f n
  lower : ∀ n h (c : Component (I := I) (f := f) n) (j : Repetition (I := I) (f := f) n),
    inversePower n a / 2 <
      (((sender n h).setup (width d a C n)).input (width d a C n)).native.recorder.pair c j →
      gain d a C n ≤ (V19HeavyPooledInversion.experiment (f n) (readAt n h c j) true).toReal

namespace Family

variable (S : Family I f sign k a C)

abbrev width (_ : Family I f sign k a C) (n : ℕ) := V19MeasuredCHVFamily.width d a C n

abbrev input (n : ℕ) (h : (grid I f).normal n = true) :=
  ((S.sender n h).setup (S.width n)).input (S.width n)

def read (n : ℕ) : V19HeavyPooledInversion.Local I f n :=
  if h : (grid I f).normal n = true then S.readAt n h else fun _ _ _ => PMF.pure none

def pooled : InverterLaw d := V19HeavyPooledInversion.pooled I f S.read

theorem read_normal (n : ℕ) (h : (grid I f).normal n = true) : S.read n = S.readAt n h := by
  rw [read,dite_eq_left h]

def collision : V19UniformCollisionBackend.Attack F :=
  V19UniformCollisionPublic.heavyFamily (OwfCommit.V19FiniteGateCompiler.normal (I := I) (f := f))
    (fun n h => (S.input n (OwfCommit.V19FiniteGateCompiler.normal (I := I) (f := f) n h)).native.recorder)
    (fun n => OwfCommit.V19FiniteGateCompiler.exponent (I := I) (f := f) n k)
    (fun n _ => ((S.input n _).native.scheduled).1)

theorem registered (attack : F.Attack)
    (registration : V19UniformCollisionBackend.Registration F attack S.collision) (n : ℕ)
    (large : OwfCommit.V19FiniteGateCompiler.N (I := I) (f := f) ≤ n) :
    (S.input n (OwfCommit.V19FiniteGateCompiler.normal (I := I) (f := f) n large)).native.recorder.collision =
      F.targetHashGame.experiment attack n :=
  V19UniformCollisionPublic.registered_heavy_game _ _ _ _ registration n large

/-- The actual shared-bank pair is the event of a Boolean PMF. -/
theorem pair_le_one (n : ℕ) (h : (grid I f).normal n = true)
    (c : Component (I := I) (f := f) n) (j : Repetition (I := I) (f := f) n) :
    (S.input n h).native.recorder.pair c j ≤ 1 := by
  let Q := (S.input n h).native.recorder
  change (V19HeavySourceCost.pairLaw I f Q.circuit n h Q.ops Q.initial Q.base
    (W := Q.W) c (OwfCommit.V19PublicModel.copy I f c j) true).toReal ≤ 1
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)

private abbrev calibratedGain (n : ℕ) :=
  (V19FixedCHVBudget.epsilonQ n a : ℝ)^2 / (V19SourceBudget.denominator n (d n) (C n) : ℝ) -
    1 / (V19FixedCHVBudget.range d n a (C n) : ℝ)

/-- The public numerical schedule suffices to turn the local measured
guarantee into the pooled extraction certificate, including abort padding. -/
theorem extraction (n : ℕ) (h : (grid I f).normal n = true) (e : ℕ)
    (floor : inversePower n a ≤
      V19HeavyPooledBudget.threshold I f n k / V19OrderedPublic.repetitionCount I f n)
    (nonneg : (inversePower n a)^2 / (8 * (V19SourceBudget.denominator n (d n) (C n) : ℝ)) ≤
      calibratedGain (d := d) (a := a) (C := C) n)
    (budget : inversePower n e ≤ (inversePower n a / 2) * calibratedGain (d := d) (a := a) (C := C) n) :
    V19PublicModel.Extraction f S.pooled n
      (V19OrderedPublic.forcedAverage I f n (S.input n h).native.recorder.pair)
      (V19HeavyPooledBudget.threshold I f n k) (inversePower n e) := by
  have same : calibratedGain (d := d) (a := a) (C := C) n = gain d a C n := by
    unfold calibratedGain gain
    rw [V19FixedCHVBudget.epsilon_cast,V19SourceBudget.cast_denominator]
    rfl
  have positive : 0 ≤ gain d a C n := by
    rw [← same]
    exact (div_nonneg (sq_nonneg _) (by positivity)).trans nonneg
  refine V19PublicModel.Extraction.fixed I S.read (S.input n h).native.recorder.pair rfl
    (inversePower n a / 2) (gain d a C n) positive (S.pair_le_one n h) ?_ rfl ?_ ?_
  · intro c j reached
    rw [S.read_normal n h]
    exact S.lower n h c j reached
  · linarith only [floor]
  · simpa only [same] using budget

end Family

/-- The same backend obligations as the public finite gate construction.
The inverter implements the compiled measured mixture. -/
structure Programs (S : Family I f sign k a C) (p : B.Attack) where
  inverter : V19ApproximateInverter.Implementation M S.pooled
  attack : F.Attack
  registration : V19UniformCollisionBackend.Registration F attack S.collision
  openings : ∀ᶠ n in atTop, ∀ h, Nonempty (V19RootScheduledOpening.Original (S.sender n h) p)

def Programs.ofInterpreter (S : Family I f sign k a C) (interp : Interpreter)
    (efficient : BitProtocol → Prop) (live : BitProtocol → ℕ → Transcript → Bool) (p : interp.Program)
    (inverter : V19ApproximateInverter.Implementation M S.pooled) (attack : F.Attack)
    (reg : V19UniformCollisionBackend.Registration F attack S.collision)
    (stopping : ∀ n, live (OwfCommit.V19PublicModel.Protocol I f) n = (V19Abort.rule I.wire f).valid n)
    (sender : ∀ᶠ n in atTop, ∀ h, (S.sender n h).circuit = interp.circuit (OwfCommit.V19PublicModel.Protocol I f) p n) :
    Programs S (M := M) (B := interp.semantics efficient live) p where
  inverter := inverter
  attack := attack
  registration := reg
  openings := sender.mono fun n same h =>
    ⟨V19RootScheduledOpening.ofInterpreter (S.sender n h) interp efficient live p (same h) (stopping n)⟩

structure Backend (I : Index F) (f : FunctionFamily d) (M : ComputationModel d) (B : SenderSemantics) where
  estimates : V19FiniteGateCompiler.Estimates
  honest : B.uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f)
  hash : NativeTargetHash.ClassicalTargetReduction F M f
  width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l
  constant : ℕ → ℕ+
  growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (constant n : ℕ) ≤ c*(n+1)^l
  compile : ∀ (p : B.Attack) (sign : Bool) (k a : ℕ),
    ∃ S : Family I f sign k a constant, Nonempty (Programs S (M := M) p)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2000 in
def Backend.reductions (K : Backend I f M B) (imageWidth : ∃ c l : ℕ, ∀ n, d n ≤ c*(n+1)^l) :
    V19PublicRepairSchedule.Implementation I f (V19ApproximateInverter.model M) B where
  efficient := K.honest
  target := V19ApproximateInverter.target K.hash
  hashInput := K.width
  compile p sign k := by
    obtain ⟨c,l,image⟩ := imageWidth
    obtain ⟨a,e,_,cal⟩ := V19FixedCHVBudget.calibration I f k K.constant K.width
      ⟨c,l,Eventually.of_forall image⟩ K.growth
    obtain ⟨S,⟨P⟩⟩ := K.compile p sign k a
    let machine : (V19ApproximateInverter.model M).UniformQPT := ⟨S.pooled,P.inverter⟩
    refine ⟨⟨P.attack,machine,e,?_⟩⟩
    filter_upwards [P.openings,cal,eventually_ge_atTop (OwfCommit.V19FiniteGateCompiler.N (I := I) (f := f))]
      with n opening budget large
    let h := OwfCommit.V19FiniteGateCompiler.normal (I := I) (f := f) n large
    obtain ⟨small⟩ := opening h
    let G := S.sender n h
    let b := S.width n
    let X := (S.input n h).native
    let word := (G.setup b).word b
    let A := V19RootScheduledAnalysis.rootAnalysis G b K.estimates
    let openingMap := V19RootScheduledOpening.installed G b small
    refine ⟨{ normal := h
              recorder := X.recorder
              valid := X.valid word A.root
              scheduled := X.scheduled
              openingMap := V19HeavyRootCompatibility.operationalToInterface I f X.circuit n h X.reflects sign
                X.factory X.blank k _ X.estimates X.ref X.reference X.estimate X.repair openingMap
              implementsCollision := S.registered P.attack P.registration n large
              pairExtraction := ?_
              localRepair := (S.input n h).calibratedRepair word A.root
                (V19RootScheduledLoss.source_tails G b K.estimates) A.rates }⟩
    obtain ⟨threshold,_,_,_,gainFloor,outputFloor⟩ := budget
    change V19PublicModel.Extraction f S.pooled n
      (V19OrderedPublic.forcedAverage I f n X.recorder.pair)
      (OwfCommit.V19PublicModel.allocation I f n k X.recorder.W / (X.recorder.T : ℝ)) (inversePower n e)
    rw [X.scheduled.1,X.scheduled.2.1]
    apply S.extraction n h e threshold gainFloor
    simpa only [Family.calibratedGain,V19FixedCHVBudget.epsilon_cast] using outputFloor

theorem commitment (hf : IsPostQuantumOWF M f) (K : Backend I f M B) :
    B.uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f) ∧
      PerfectlyCorrect (OwfCommit.V19PublicModel.Protocol I f) ∧
      StatisticallyHiding B.execution (OwfCommit.V19PublicModel.Protocol I f) ∧
      CollapseBinding B.execution (OwfCommit.V19PublicModel.Protocol I f) :=
  V19PublicRepairSchedule.commitment I f ((V19ApproximateInverter.owf_iff M f).mpr hf)
    (K.reductions hf.outputLength)

theorem mainClaim (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (Backend I f M B)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,I,⟨K⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨OwfCommit.V19PublicModel.Protocol I f,commitment hf K⟩

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
theorem argument {K R} (D : WitnessPreservingReduction K R) (hf : IsPostQuantumOWF M f) (S : Backend I f M B)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (OwfCommit.V19PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (OwfCommit.V19PublicModel.Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (OwfCommit.V19PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion D U B.execution H (OwfCommit.V19PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  V19PublicRepairSchedule.argument I f D ((V19ApproximateInverter.owf_iff M f).mpr hf)
    (S.reductions hf.outputLength) U C N backend honest

end
end OwfCommit.V19MeasuredCHVFamily
