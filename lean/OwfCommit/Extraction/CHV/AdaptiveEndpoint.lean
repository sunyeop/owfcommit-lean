import OwfCommit.Extraction.CHV.LeafScore
import OwfCommit.Extraction.CHV.NativeSchedule
import OwfCommit.Extraction.CHV.PublicSchedule
import OwfCommit.Extraction.CHV.PaperInterpreter

/-! The public adaptive score under the native preparation and the paper's
independent context, target and strategy draws. -/
namespace OwfCommit.CHVAdaptiveEndpoint

open ClassicalInteraction InteractiveHashing Matrix NativeSenderOpening ProverInstruments
open SourceRootReadout SourceStopExecution HeavyParentInstrument PreKeyInstrument
open PublicHashKey OperationalPooledCHV CHVPrefixExecution CHVGlobalPadding
open CHVBranchTransport CHVScheduleComparison
open scoped Classical ENNReal
noncomputable section

attribute [local instance] nodeFintype
attribute [local irreducible] ProtocolGrid.schedule
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open private OwfCommit.CHVOutputOracle.Memory from OwfCommit.Extraction.CHV.OutputOracle
open private OwfCommit.CHVIdealStrategy.targetFor from OwfCommit.Extraction.CHV.IdealStrategy
open private OwfCommit.CHVPaperEndpoint.q_pos OwfCommit.CHVPaperEndpoint.eta_le from OwfCommit.Extraction.CHV.PaperEndpoint
open private OwfCommit.CHVTerminalTrace.law_trace_real from OwfCommit.Extraction.CHV.TerminalTrace
open private OwfCommit.CHVLeafScore.branchOperator_effect from OwfCommit.Extraction.CHV.LeafScore
open private OwfCommit.SourceRootReadout.trace_unitReference from OwfCommit.Recording.SourceRootReadout
open private OwfCommit.FixedCHVEndpoint.extractionDenominator from OwfCommit.Extraction.CHV.FixedCHVEndpoint

section Scores

variable {d : ℕ} {A : Type}

private def effectScore (E : Operator d) : Operator d →ₗ[ℂ] ℂ where
  toFun ρ := (E * ρ).trace
  map_add' ρ σ := by rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' c ρ := by rw [Matrix.mul_smul,Matrix.trace_smul,RingHom.id_apply]

private theorem bind_real {α : Type} [Fintype α] (p : PMF α) (games : α → PMF Bool) :
    ((p.bind games) true).toReal = ∑ x, (p x).toReal * ((games x) true).toReal := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum
    (fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((games x).apply_ne_top true))]
  simp only [ENNReal.toReal_mul]

/-- The preparation's posterior weights are included in its raw branch
operators, even when a path has probability zero. -/
private theorem run_linear_test (P : Program A d) (ρ : State d)
    (game : A × State d → PMF Bool) (test : A → Operator d →ₗ[ℂ] ℂ)
    (agrees : ∀ a σ, ((game (a,σ)) true).toReal = (test a σ.density).re) :
    (((P.run ρ).bind game) true).toReal =
      (∑ t : P.Path, test (P.report t) (branchOperator P.instrument t ρ.density)).re := by
  rw [Program.run,measured,PMF.bind_map,PMF.bind_map,bind_real,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro t _
  change (Quantum.law P.instrument ρ t).toReal *
    ((game (P.report t,Quantum.posterior P.instrument ρ t)) true).toReal = _
  rw [agrees,show branchOperator P.instrument t ρ.density =
    (Quantum.law P.instrument ρ t).toReal • (Quantum.posterior P.instrument ρ t).density from
      (Quantum.posterior_weight P.instrument ρ t).symm]
  rw [LinearMap.map_smul_of_tower,Complex.smul_re,smul_eq_mul]

private theorem run_measurement_score (P : Program A d) (ρ : State d) (J : A → Instrument Bool d) :
    (((P.run ρ).bind fun (x,σ) => Quantum.law (J x) σ) true).toReal =
      (score P (measurementTest J true) (unitReference ρ.density)).re := by
  rw [run_linear_test P ρ _ (fun x => effectScore (readEffect (J x) true))]
  · apply congrArg Complex.re
    apply Finset.sum_congr rfl
    intro t _
    change (readEffect (J (P.report t)) true * branchOperator P.instrument t ρ.density).trace =
      ((J (P.report t)).branch true (P.instrument.branch t (unitReference ρ.density))).trace
    rw [unitReference_branch,unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference,
      OwfCommit.CHVLeafScore.branchOperator_effect]
  · intro a σ
    have law := OwfCommit.CHVTerminalTrace.law_trace_real (J a) true σ
    rw [unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference,
      OwfCommit.CHVLeafScore.branchOperator_effect] at law
    exact law

end Scores

section Native

open CHVTerminalTrace CHVUniformTarget

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "m₀" => (TreeSourceExtraction.pivots n (D n))
local notation "k₀" => (ThresholdParameters.output n 0)
local notation "q₀" => (TreeSourceExtraction.labelWidth n (D n))
local notation "d₀" => (X.recorder.circuit.memory)
local notation "memType" => (OwfCommit.CHVOutputOracle.Memory X c)
local notation "S₀" => (Schedule (normal := normal) c j context)

variable (θ : ℝ) (pos : 0 < θ) (small : θ ≤ 1/2)
local notation "η" => (θ / q₀)
local notation "hp" => (div_pos pos (OwfCommit.CHVPaperEndpoint.q_pos normal))
local notation "hu" => (OwfCommit.CHVPaperEndpoint.eta_le θ pos small normal)

variable (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))
local notation "w₀" => (k₀+(m₀-cut.val))
local notation "Out" => (PublicTranscript cut.val w₀ × Coord X)
local notation "K₀" => (CHVPaperEndpoint.atDepth X c j θ pos small cut)
local notation "target₀" => (CHVPrefixExecution.target (b := b) c j context)

/-- Physical effect of the fixed public schedule at the actual CHV cut,
with the original tail and paired readout as its terminal bank effect. -/
def physicalEffect (s : Fin (cut.val+1)) (v : (S₀).Context)
    (pick : Pick X) (ctrl : Coord X) (memory : memType) :=
  CHVPublicSchedule.effect (selectedRows X c j pick) (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
    η hp hu (fun wire => CHVLeafScore.globalEffect X c j pick ctrl cut context wire v memory true)
    cut.val (CHVPublicSchedule.Plan.fromChoice s) [] (OwfCommit.CHVIdealStrategy.targetFor cut (target₀ v))

def physicalScore (s : Fin (cut.val+1)) (v : (S₀).Context) (pick : Pick X) (ctrl : Coord X) (memory : memType) :
    Operator d₀ →ₗ[ℂ] ℂ :=
  let J : Matrix (Global (selectedRows X c j pick) cut.val w₀ 0 ctrl) (Fin d₀) ℂ :=
    CHVRetainedTag.bankInjection (selectedRows X c j pick) (fun _ => 0)
  let E := physicalEffect X c j context θ pos small cut s v pick ctrl memory
  { toFun ρ := (E * embed J ρ).trace
    map_add' ρ σ := by simp only [embed,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
    map_smul' x ρ := by
      simp only [embed,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,RingHom.id_apply] }

def terminalScore (v : (S₀).Context) (pick : Pick X) (memory : memType) :
    CHVNativeSchedule.TerminalTest d₀ (Coord X) cut.val w₀ := fun result =>
  effectScore (readEffect (terminal X c j context v pick memory (some ⟨cut,result⟩)) true)

theorem terminalScore_apply (v : (S₀).Context) (pick : Pick X) (memory : memType)
    (result : Out) (ρ : Operator d₀) :
    terminalScore X c j context cut v pick memory result ρ =
      (readEffect (terminal X c j context v pick memory (some ⟨cut,result⟩)) true * ρ).trace := rfl

theorem physicalEffect_eq (s : Fin (cut.val+1)) (v : (S₀).Context)
    (pick : Pick X) (ctrl : Coord X) (memory : memType) :
    physicalEffect X c j context θ pos small cut s v pick ctrl memory =
      CHVPublicSchedule.effect (selectedRows X c j pick) (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
        η hp hu (CHVHistoryEffect.terminal (selectedRows X c j pick)
          (fun result => readEffect (terminal X c j context v pick memory (some ⟨cut,result⟩)) true))
        cut.val (CHVPublicSchedule.Plan.fromChoice s) [] (OwfCommit.CHVIdealStrategy.targetFor cut (target₀ v)) := by
  unfold physicalEffect
  simp_rw [CHVLeafScore.globalEffect_eq_history_terminal]

/-- The fixed-strategy comparison can be proved before sampling the
strategy, target, context or the sender's preparation path. -/
def AgreeAtDepth : Prop :=
  ∀ (s : Fin (cut.val+1)) (v : (S₀).Context) (pick : Pick X) (ctrl : Coord X) (memory : memType)
    (ρ : Operator d₀),
    physicalScore X c j context θ pos small cut s v pick ctrl memory ρ =
      CHVNativeSchedule.branchScore (selectedRows X c j pick) η hp hu cut.val w₀ 0 s
        (OwfCommit.CHVIdealStrategy.targetFor cut (target₀ v)) ctrl
        (terminalScore X c j context cut v pick memory) ρ

private def stopMeasurement (v : (S₀).Context) (pick : Pick X) (memory : memType) :
    Option Out → Instrument Bool d₀ :=
  terminal X c j context v pick memory ∘ Option.map (fun result => ⟨cut,result⟩)

private theorem stopMeasurement_abort (v : (S₀).Context) (pick : Pick X) (memory : memType) :
    measurementTest (r := 1) (stopMeasurement X c j context cut v pick memory) true none = 0 := by
  ext ρ : 1
  exact terminal_abort X c j context v pick memory ρ

private theorem terminalScore_eq (v : (S₀).Context) (pick : Pick X) (memory : memType) :
    terminalScore X c j context cut v pick memory = CHVNativeSchedule.nativeTest
      (measurementTest (stopMeasurement X c j context cut v pick memory) true) := by
  funext result
  ext ρ : 1
  let J := terminal X c j context v pick memory (some ⟨cut,result⟩)
  change (readEffect J true * ρ).trace = (J.branch true (unitReference ρ)).trace
  rw [unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference,
    OwfCommit.CHVLeafScore.branchOperator_effect]

theorem physicalScore_eq_observed (same : AgreeAtDepth X c j context θ pos small cut)
    (s : Fin (cut.val+1)) (v : (S₀).Context) (pick : Pick X) (ctrl : Coord X) (memory : memType)
    (ρ : State d₀) :
    (physicalScore X c j context θ pos small cut s v pick ctrl memory ρ.density).re =
      ((((K₀ s v.1 (target₀ v) pick ctrl).run ρ).bind
        (CHVQueryStrategy.observedAtStop X c j context v pick memory)) true).toReal := by
  rw [same s v pick ctrl memory ρ.density,terminalScore_eq,CHVNativeSchedule.branchScore_eq
    _ _ _ _ _ _ _ _ _ _ _ (stopMeasurement_abort X c j context cut v pick memory),
    CHVNativeSchedule.selected_nodes]
  have observed : CHVQueryStrategy.observedAtStop X c j context v pick memory =
      fun (out,σ) => Quantum.law (terminal X c j context v pick memory out) σ := by
    funext o
    obtain ⟨out,σ⟩ := o
    exact (terminal_law X c j context v pick memory out σ).symm
  rw [observed,run_measurement_score]
  rfl

local notation "prep" => (CHVSourceInput.selectedProgram X c j)
local notation "initial" => (X.recorder.circuit.initial)

/-- Sum the physical scores with their actual unnormalized preparation
states. Prefix aborts contribute zero before any adaptive query. -/
def preparedScore (s : Fin (cut.val+1)) (v : (S₀).Context) : ℝ :=
  (∑ path : (prep).Path,
    match (prep).report path with
    | some (pick,some (t,ctrl,memory)) =>
      physicalScore X c j context θ pos small cut s v pick (t,ctrl) memory
        (branchOperator (prep).instrument path (initial).density)
    | _ => 0).re

theorem preparedScore_eq (same : AgreeAtDepth X c j context θ pos small cut)
    (s : Fin (cut.val+1)) (v : (S₀).Context) :
    preparedScore X c j context θ pos small cut s v =
      ((CHVQueryStrategy.stoppedObservation X c j context
        (CHVUniformTarget.adapt X c j context (K₀ s)) v) true).toReal := by
  unfold CHVQueryStrategy.stoppedObservation
  rw [run_linear_test (prep) (initial) _
    (fun a => match a with
      | some (pick,some (t,ctrl,memory)) => physicalScore X c j context θ pos small cut s v pick (t,ctrl) memory
      | _ => 0)]
  · unfold preparedScore
    apply congrArg Complex.re
    apply Finset.sum_congr rfl
    intro path _
    rcases (prep).report path with _ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩ <;> rfl
  · rintro (_ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩) σ
    · simp
    · simp
    · exact (physicalScore_eq_observed X c j context θ pos small cut same s v pick (t,ctrl) memory σ).symm

/-- Draw the public context and independent uniform target through the
native seed schedule, then average the independent strategy draw. -/
def physicalProbability : ℝ :=
  ∑ s : Fin (cut.val+1), ((PMF.uniformOfFintype (Fin (cut.val+1))) s).toReal *
    ∑ v : (S₀).Context, (S₀).weight v * preparedScore X c j context θ pos small cut s v

theorem physicalProbability_eq (same : AgreeAtDepth X c j context θ pos small cut) :
    physicalProbability X c j context θ pos small cut =
      (((PMF.uniformOfFintype (Fin (cut.val+1))).bind
        (CHVStrategyCoins.trial X c j context K₀)) true).toReal := by
  rw [physicalProbability,bind_real]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  change _ = successProbability X c j context (K₀ s)
  rw [successProbability_eq]
  simp only [preparedScore_eq X c j context θ pos small cut same]

section Fixed

variable (cfg : CHVDiscreteCut.Parameters) (a : ℕ)
local notation "integerCut" => (CHVDiscreteCut.depth m₀ n a cfg.cutoff)

abbrev FixedAgreement := AgreeAtDepth X c j context cfg.coin cfg.positive_real cfg.half_real integerCut

def fixedPhysicalProbability : ℝ :=
  physicalProbability X c j context cfg.coin cfg.positive_real cfg.half_real integerCut

theorem fixedPhysicalProbability_eq (same : FixedAgreement X c j context cfg a) :
    fixedPhysicalProbability X c j context cfg a = CHVPaperEndpoint.fixedProbability X c j context cfg a :=
  physicalProbability_eq X c j context cfg.coin cfg.positive_real cfg.half_real integerCut same

/-- The fair-bit implementation retains at least half of the ideal
uniform physical strategy score. -/
theorem fixedPhysical_le_twice (same : FixedAgreement X c j context cfg a) :
    fixedPhysicalProbability X c j context cfg a ≤ 2 * successProbability X c j context
      (CHVStrategyCoins.selectStrategy X (CHVPaperEndpoint.atDepth X c j cfg.coin
        cfg.positive_real cfg.half_real integerCut)) := by
  rw [fixedPhysicalProbability_eq X c j context cfg a same]
  exact CHVStrategyCoins.uniform_le X c j context _

end Fixed
end Native

section Paper

open NativeCHVCompiler
open private OwfCommit.PaperInterpreter.Native from OwfCommit.Extraction.CHV.PaperInterpreter

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  (J : Interpreter) (p : J.Program) (sign : Bool) (k a : ℕ) (C : ℕ+)
  (reflection : Reflection (I := I) (f := f) J p) (cfg : CHVDiscreteCut.Parameters)

local notation "paperNative" => (OwfCommit.PaperInterpreter.Native J p sign k a C reflection)
local notation "pointLaw" => (PMF.pure (0 : Fin 1))

def PaperAgreement : Prop := ∀ n (h : (ProtocolGrid.schedule I.wire f).normal n = true) c j,
  FixedAgreement (paperNative n h) c j pointLaw cfg a

def Estimate : Prop := ∀ n (h : (ProtocolGrid.schedule I.wire f).normal n = true) c j,
  let ε := inversePower n a / 2
  ε < CHVUniformTarget.honest (paperNative n h) c j pointLaw →
    ε^2 / OwfCommit.FixedCHVEndpoint.extractionDenominator (d := D) (n := n) C ≤
      fixedPhysicalProbability (paperNative n h) c j pointLaw cfg a

theorem estimate_to_paper (same : PaperAgreement J p sign k a C reflection cfg)
    (estimate : Estimate J p sign k a C reflection cfg) :
    PaperInterpreter.Estimate J p sign k a C reflection cfg := by
  intro n h c j
  dsimp only
  intro above
  have bound := estimate n h c j above
  rwa [fixedPhysicalProbability_eq (paperNative n h) c j pointLaw cfg a (same n h c j)] at bound

end Paper
end
end OwfCommit.CHVAdaptiveEndpoint
