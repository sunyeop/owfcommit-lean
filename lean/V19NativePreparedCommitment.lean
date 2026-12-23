import V19NativeCHVCompiler
import V19PooledInverterInstrument
import V19PrecisionInverter
import V19UniformCollisionRegistration
import V19UniformPublicStop

/-! Apply the quantitative binding theorem directly to the native
collision experiment. The collision code is interpreted by the typed
hash reduction, while the commitment keeps its original public wires. -/
namespace OwfCommit.V19NativePreparedCommitment

open Filter NativeSenderOpening V19PublicKey V19MeasuredCHVFamily V19PublicModelAsymptotic
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19PublicModel.Protocol OwfCommit.V19PublicModel.allocation from V19PublicModel
open private OwfCommit.V19FiniteGateCompiler.normal OwfCommit.V19FiniteGateCompiler.N
  from V19FiniteGateCompiler
open private OwfCommit.V19MeasuredCHVFamily.Family.calibratedGain from V19MeasuredCHVFamily
open private OwfCommit.ofReal_inversePower from MainTheorem

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} {B : SenderSemantics}

structure Prepared {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+} (S : Family I f sign k a C) (p : B.Attack) where
  inverter : V19PrecisionInverter.Implementation M f S.pooled
  collision : Negligible (fun n => V19UniformCollisionBackend.programGame (S.collision n) true)
  openings : ∀ᶠ n in atTop, ∀ h, Nonempty (V19RootScheduledOpening.Original (S.sender n h) p)

theorem recorder_game {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+}
    (S : Family I f sign k a C) (n : ℕ)
    (large : OwfCommit.V19FiniteGateCompiler.N (I := I) (f := f) ≤ n) :
    (S.input n (OwfCommit.V19FiniteGateCompiler.normal (I := I) (f := f) n large)).native.recorder.collision =
      V19UniformCollisionBackend.programGame (S.collision n) := by
  unfold Family.collision V19UniformCollisionPublic.heavyFamily
  rw [V19UniformCollisionBackend.eventual_at _ _ _ _ large]
  exact (V19UniformCollisionPublic.heavy_game ..).symm

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
theorem collapseBinding (hf : IsPostQuantumOWF M f) (estimates : V19FiniteGateCompiler.Estimates)
    (width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (C : ℕ → ℕ+) (growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (C n : ℕ) ≤ c*(n+1)^l)
    (compile : ∀ (p : B.Attack) (sign : Bool) (k a : ℕ),
      ∃ S : Family I f sign k a C, Nonempty (Prepared (M := M) S p)) :
    CollapseBinding B.execution (OwfCommit.V19PublicModel.Protocol I f) := by
  intro p
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  obtain ⟨c,i,image⟩ := hf.outputLength
  obtain ⟨a,e,_,cal⟩ := V19FixedCHVBudget.calibration I f k C width
    ⟨c,i,Eventually.of_forall image⟩ growth
  obtain ⟨l,poly⟩ := V19PublicModelSchedule.polynomial I f width k
  have both (sign : Bool) : ∀ᶠ n in atTop,
      orient sign ((B.openingTest (OwfCommit.V19PublicModel.Protocol I f) p n).signedGap
        (OwfCommit.V19PublicModel.Protocol I f) n) < inversePower n k := by
    obtain ⟨S,⟨P⟩⟩ := compile p sign k a
    let machine : (V19PrecisionInverter.model M f).UniformQPT := ⟨S.pooled,P.inverter⟩
    filter_upwards [P.openings,cal,poly,eventually_ge_atTop (OwfCommit.V19FiniteGateCompiler.N (I := I) (f := f)),
      eventually_ge_atTop (128 : ℕ),V19PublicModelAsymptotic.eventually_toReal_lt P.collision (k+k+l+1),
      V19PublicModelAsymptotic.eventually_toReal_lt (P.inverter.oneWay hf) e,
      V19PublicModelAsymptotic.repetition_small (k+l+1),V19PublicModelAsymptotic.second_small I f (k+k+(l+1))]
      with n openings budget poly large length col inv tail eps
    let h := OwfCommit.V19FiniteGateCompiler.normal (I := I) (f := f) n large
    obtain ⟨opening⟩ := openings h
    let G := S.sender n h
    let b := S.width n
    let X := (S.input n h).native
    let word := (G.setup b).word b
    let A := V19RootScheduledAnalysis.rootAnalysis G b estimates
    let V := X.valid word A.root
    let map := V19RootScheduledOpening.installed G b opening
    let localRepair := (S.input n h).calibratedRepair word A.root
      (V19RootScheduledLoss.source_tails G b estimates) A.rates
    let Q : V19PublicModel.NativeLength I f (M := V19PrecisionInverter.model M f) p sign k l e n machine :=
      { normal := h
        recorder := X.recorder
        valid := V
        openingMap := V19HeavyRootCompatibility.operationalToInterface I f X.circuit n h X.reflects sign
          X.factory X.blank k _ X.estimates X.ref X.reference X.estimate X.repair map
        polynomial := by rw [X.scheduled.1]; exact poly.1
        slotsBudget := by rw [X.scheduled.1]; exact V19PublicModelSchedule.slots_budget I f n k
        samplingBudget := by
          unfold V19PublicModel.Recorder.sampleCost
          rw [X.scheduled.1,X.scheduled.2.1,X.scheduled.2.2]
          exact V19PublicModelSchedule.sampling_budget I f n k
        pairExtraction := by
          obtain ⟨threshold,_,_,_,gainFloor,outputFloor⟩ := budget
          change V19PublicModel.Extraction f S.pooled n
            (V19OrderedPublic.forcedAverage I f n X.recorder.pair)
            (OwfCommit.V19PublicModel.allocation I f n k X.recorder.W / (X.recorder.T : ℝ)) (inversePower n e)
          rw [X.scheduled.1,X.scheduled.2.1]
          apply S.extraction n h e threshold gainFloor
          simpa only [OwfCommit.V19MeasuredCHVFamily.Family.calibratedGain,V19FixedCHVBudget.epsilon_cast]
            using outputFloor
        repairBudget := V19PublicRepairSchedule.repair_budget X.recorder V k localRepair }
    apply Q.below (by omega) _ inv tail.le (eps h)
    change (X.recorder.collision true).toReal ≤ _
    rw [recorder_game S n large]
    exact col.le
  filter_upwards [both false,both true] with n pos neg
  rw [← OwfCommit.ofReal_inversePower]
  apply (ENNReal.ofReal_lt_ofReal_iff (inverse_pos n k)).mpr
  apply abs_lt.mpr
  simp only [orient,Bool.false_eq_true,ite_false,ite_true] at pos neg
  exact ⟨neg_lt.mp neg,pos⟩

open V19NativeCHVCompiler (Reflection InterpreterEndpoints interpreterFamily)
open V19UniformCollisionRegistration (Request interpreterHash compileRequest)

def InterpreterRun (J : Interpreter) (p : J.Program) (sign : Bool) (k a : ℕ) (c : ℕ+)
    (reflection : Reflection (I := I) (f := f) J p) : Prop :=
  ∃ endpoints : InterpreterEndpoints (I := I) (f := f) J p sign k a c reflection,
    Nonempty (V19PrecisionInverter.Implementation M f
      (interpreterFamily (I := I) (f := f) J p sign k a c reflection endpoints).pooled)

theorem InterpreterRun.ofNativeSynthesis (J : Interpreter) (p : J.Program) (sign : Bool) (k a : ℕ) (c : ℕ+)
    (reflection : Reflection (I := I) (f := f) J p)
    (endpoints : InterpreterEndpoints (I := I) (f := f) J p sign k a c reflection)
    (impl : V19PooledInverterInstrument.Synthesis M
      (V19PooledInverterInstrument.native (interpreterFamily J p sign k a c reflection endpoints)).readAt) :
    InterpreterRun (M := M) J p sign k a c reflection :=
  ⟨endpoints,⟨V19PooledInverterInstrument.implementNative _ impl⟩⟩

def InterpreterTarget (J : Interpreter) (reflection : ∀ p, Reflection (I := I) (f := f) J p) (c : ℕ+) :=
  NativeTargetHash.ClassicalTargetReduction (interpreterHash I f J reflection c) M f

abbrev semantics (J : Interpreter) (efficient : BitProtocol → Prop) :=
  J.semantics efficient (V19UniformPublicStop.live I.wire f)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
theorem commitment (hf : IsPostQuantumOWF M f) {J : Interpreter} {efficient : BitProtocol → Prop}
    (estimates : V19FiniteGateCompiler.Estimates)
    (honest : efficient (OwfCommit.V19PublicModel.Protocol I f))
    (width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (constant : ℕ+) (reflection : ∀ p : J.Program, Reflection (I := I) (f := f) J p)
    (target : InterpreterTarget (I := I) (f := f) (M := M) J reflection constant)
    (compile : ∀ (p : J.Program) (sign : Bool) (k a : ℕ),
      InterpreterRun (I := I) (f := f) (M := M) J p sign k a constant (reflection p)) :
    (semantics (I := I) (f := f) J efficient).uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f) ∧
      PerfectlyCorrect (OwfCommit.V19PublicModel.Protocol I f) ∧
      StatisticallyHiding (semantics (I := I) (f := f) J efficient).execution
        (OwfCommit.V19PublicModel.Protocol I f) ∧
      CollapseBinding (semantics (I := I) (f := f) J efficient).execution (OwfCommit.V19PublicModel.Protocol I f) := by
  refine ⟨honest,V19PublicTheorem.perfectlyCorrect I.wire f,
    V19PublicHiding.statisticallyHiding _ I.wire f,?_⟩
  apply collapseBinding hf estimates width (fun _ => constant)
    ⟨constant,0,Eventually.of_forall fun _ => by simp⟩
  intro p sign k a
  obtain ⟨endpoints,⟨machine⟩⟩ := compile p sign k a
  let S := interpreterFamily J p sign k a constant (reflection p) endpoints
  let code : Request J := ⟨p,sign,k,a⟩
  have eq : compileRequest I f J reflection constant code = S.measured.collision :=
    V19UniformCollisionRegistration.compileRequest_eq I f J reflection constant code S.measured (fun _ _ => rfl)
  have nativeCol := V19UniformCollisionRegistration.negligible
    (compileRequest I f J reflection constant) hf target code
  have col : Negligible (fun n => V19UniformCollisionBackend.programGame (S.measured.collision n) true) :=
    congrArg (fun program => Negligible (fun n =>
      V19UniformCollisionBackend.programGame (program n) true)) eq ▸ nativeCol
  refine ⟨S.measured,⟨machine,col,Eventually.of_forall fun n h => ⟨?_⟩⟩⟩
  exact V19RootScheduledOpening.ofInterpreter (S.sender n h) J efficient _ p rfl
    (V19UniformPublicStop.stopping I.wire f _ n)

end
end OwfCommit.V19NativePreparedCommitment
