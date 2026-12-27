import OwfCommit.Extraction.CHV.NativeCHVCompiler
import OwfCommit.OneWayness.PooledInverterInstrument
import OwfCommit.OneWayness.PrecisionInverter
import OwfCommit.Binding.Reduction.UniformCollisionRegistration
import OwfCommit.Model.UniformPublicStop

/-! Apply the quantitative binding theorem directly to the native
collision experiment. The collision code is interpreted by the typed
hash reduction, while the commitment keeps its original public wires. -/
namespace OwfCommit.NativePreparedCommitment

open Filter NativeSenderOpening PublicHashKey MeasuredCHVFamily PublicModelAsymptotic
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.PublicModel.Protocol OwfCommit.PublicModel.allocation from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.FiniteGateCompiler.normal OwfCommit.FiniteGateCompiler.N
  from OwfCommit.Circuits.Gates.FiniteGateCompiler
open private OwfCommit.MeasuredCHVFamily.Family.calibratedGain from OwfCommit.Extraction.CHV.MeasuredCHVFamily
open private OwfCommit.ofReal_inversePower from OwfCommit.Commitment.MainTheorem

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} {B : SenderSemantics}

structure Prepared {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+} (S : Family I f sign k a C) (p : B.Attack) where
  inverter : PrecisionInverter.Implementation M f S.pooled
  collision : Negligible (fun n => UniformCollisionBackend.programGame (S.collision n) true)
  openings : ∀ᶠ n in atTop, ∀ h, Nonempty (RootScheduledOpening.Original (S.sender n h) p)

theorem recorder_game {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+}
    (S : Family I f sign k a C) (n : ℕ)
    (large : OwfCommit.FiniteGateCompiler.N (I := I) (f := f) ≤ n) :
    (S.input n (OwfCommit.FiniteGateCompiler.normal (I := I) (f := f) n large)).native.recorder.collision =
      UniformCollisionBackend.programGame (S.collision n) := by
  unfold Family.collision UniformCollisionPublic.heavyFamily
  rw [UniformCollisionBackend.eventual_at _ _ _ _ large]
  exact (UniformCollisionPublic.heavy_game ..).symm

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
theorem collapseBinding (hf : IsPostQuantumOWF M f) (estimates : FiniteGateCompiler.Estimates)
    (width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (C : ℕ → ℕ+) (growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (C n : ℕ) ≤ c*(n+1)^l)
    (compile : ∀ (p : B.Attack) (sign : Bool) (k a : ℕ),
      ∃ S : Family I f sign k a C, Nonempty (Prepared (M := M) S p)) :
    CollapseBinding B.execution (OwfCommit.PublicModel.Protocol I f) := by
  intro p
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  obtain ⟨c,i,image⟩ := hf.outputLength
  obtain ⟨a,e,_,cal⟩ := FixedCHVBudget.calibration I f k C width
    ⟨c,i,Eventually.of_forall image⟩ growth
  obtain ⟨l,poly⟩ := PublicModelSchedule.polynomial I f width k
  have both (sign : Bool) : ∀ᶠ n in atTop,
      orient sign ((B.openingTest (OwfCommit.PublicModel.Protocol I f) p n).signedGap
        (OwfCommit.PublicModel.Protocol I f) n) < inversePower n k := by
    obtain ⟨S,⟨P⟩⟩ := compile p sign k a
    let machine : (PrecisionInverter.model M f).UniformQPT := ⟨S.pooled,P.inverter⟩
    filter_upwards [P.openings,cal,poly,eventually_ge_atTop (OwfCommit.FiniteGateCompiler.N (I := I) (f := f)),
      eventually_ge_atTop (128 : ℕ),PublicModelAsymptotic.eventually_toReal_lt P.collision (k+k+l+1),
      PublicModelAsymptotic.eventually_toReal_lt (P.inverter.oneWay hf) e,
      PublicModelAsymptotic.repetition_small (k+l+1),PublicModelAsymptotic.second_small I f (k+k+(l+1))]
      with n openings budget poly large length col inv tail eps
    let h := OwfCommit.FiniteGateCompiler.normal (I := I) (f := f) n large
    obtain ⟨opening⟩ := openings h
    let G := S.sender n h
    let b := S.width n
    let X := (S.input n h).native
    let word := (G.setup b).word b
    let A := RootScheduledAnalysis.rootAnalysis G b estimates
    let V := X.valid word A.root
    let map := RootScheduledOpening.installed G b opening
    let localRepair := (S.input n h).calibratedRepair word A.root
      (RootScheduledLoss.source_tails G b estimates) A.rates
    let Q : PublicModel.NativeLength I f (M := PrecisionInverter.model M f) p sign k l e n machine :=
      { normal := h
        recorder := X.recorder
        valid := V
        openingMap := HeavyRootCompatibility.operationalToInterface I f X.circuit n h X.reflects sign
          X.factory X.blank k _ X.estimates X.ref X.reference X.estimate X.repair map
        polynomial := by rw [X.scheduled.1]; exact poly.1
        slotsBudget := by rw [X.scheduled.1]; exact PublicModelSchedule.slots_budget I f n k
        samplingBudget := by
          unfold PublicModel.Recorder.sampleCost
          rw [X.scheduled.1,X.scheduled.2.1,X.scheduled.2.2]
          exact PublicModelSchedule.sampling_budget I f n k
        pairExtraction := by
          obtain ⟨threshold,_,_,_,gainFloor,outputFloor⟩ := budget
          change PublicModel.Extraction f S.pooled n
            (OrderedPublic.forcedAverage I f n X.recorder.pair)
            (OwfCommit.PublicModel.allocation I f n k X.recorder.W / (X.recorder.T : ℝ)) (inversePower n e)
          rw [X.scheduled.1,X.scheduled.2.1]
          apply S.extraction n h e threshold gainFloor
          simpa only [OwfCommit.MeasuredCHVFamily.Family.calibratedGain,FixedCHVBudget.epsilon_cast]
            using outputFloor
        repairBudget := PublicRepairSchedule.repair_budget X.recorder V k localRepair }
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

open NativeCHVCompiler (Reflection InterpreterEndpoints interpreterFamily)
open UniformCollisionRegistration (Request interpreterHash compileRequest)

def InterpreterRun (J : Interpreter) (p : J.Program) (sign : Bool) (k a : ℕ) (c : ℕ+)
    (reflection : Reflection (I := I) (f := f) J p) : Prop :=
  ∃ endpoints : InterpreterEndpoints (I := I) (f := f) J p sign k a c reflection,
    Nonempty (PrecisionInverter.Implementation M f
      (interpreterFamily (I := I) (f := f) J p sign k a c reflection endpoints).pooled)

theorem InterpreterRun.ofNativeSynthesis (J : Interpreter) (p : J.Program) (sign : Bool) (k a : ℕ) (c : ℕ+)
    (reflection : Reflection (I := I) (f := f) J p)
    (endpoints : InterpreterEndpoints (I := I) (f := f) J p sign k a c reflection)
    (impl : PooledInverterInstrument.Synthesis M
      (PooledInverterInstrument.native (interpreterFamily J p sign k a c reflection endpoints)).readAt) :
    InterpreterRun (M := M) J p sign k a c reflection :=
  ⟨endpoints,⟨PooledInverterInstrument.implementNative _ impl⟩⟩

def InterpreterTarget (J : Interpreter) (reflection : ∀ p, Reflection (I := I) (f := f) J p) (c : ℕ+) :=
  NativeTargetHash.ClassicalTargetReduction (interpreterHash I f J reflection c) M f

abbrev semantics (J : Interpreter) (efficient : BitProtocol → Prop) :=
  J.semantics efficient (UniformPublicStop.live I.wire f)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
theorem commitment (hf : IsPostQuantumOWF M f) {J : Interpreter} {efficient : BitProtocol → Prop}
    (estimates : FiniteGateCompiler.Estimates)
    (honest : efficient (OwfCommit.PublicModel.Protocol I f))
    (width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (constant : ℕ+) (reflection : ∀ p : J.Program, Reflection (I := I) (f := f) J p)
    (target : InterpreterTarget (I := I) (f := f) (M := M) J reflection constant)
    (compile : ∀ (p : J.Program) (sign : Bool) (k a : ℕ),
      InterpreterRun (I := I) (f := f) (M := M) J p sign k a constant (reflection p)) :
    (semantics (I := I) (f := f) J efficient).uniformClassicalP (OwfCommit.PublicModel.Protocol I f) ∧
      PerfectlyCorrect (OwfCommit.PublicModel.Protocol I f) ∧
      StatisticallyHiding (semantics (I := I) (f := f) J efficient).execution
        (OwfCommit.PublicModel.Protocol I f) ∧
      CollapseBinding (semantics (I := I) (f := f) J efficient).execution (OwfCommit.PublicModel.Protocol I f) := by
  refine ⟨honest,PublicTheorem.perfectlyCorrect I.wire f,
    PublicHiding.statisticallyHiding _ I.wire f,?_⟩
  apply collapseBinding hf estimates width (fun _ => constant)
    ⟨constant,0,Eventually.of_forall fun _ => by simp⟩
  intro p sign k a
  obtain ⟨endpoints,⟨machine⟩⟩ := compile p sign k a
  let S := interpreterFamily J p sign k a constant (reflection p) endpoints
  let code : Request J := ⟨p,sign,k,a⟩
  have eq : compileRequest I f J reflection constant code = S.measured.collision :=
    UniformCollisionRegistration.compileRequest_eq I f J reflection constant code S.measured (fun _ _ => rfl)
  have nativeCol := UniformCollisionRegistration.negligible
    (compileRequest I f J reflection constant) hf target code
  have col : Negligible (fun n => UniformCollisionBackend.programGame (S.measured.collision n) true) :=
    congrArg (fun program => Negligible (fun n =>
      UniformCollisionBackend.programGame (program n) true)) eq ▸ nativeCol
  refine ⟨S.measured,⟨machine,col,Eventually.of_forall fun n h => ⟨?_⟩⟩⟩
  exact RootScheduledOpening.ofInterpreter (S.sender n h) J efficient _ p rfl
    (UniformPublicStop.stopping I.wire f _ n)

end
end OwfCommit.NativePreparedCommitment
