import V19AdaptiveTheorem

/-! The physical public-history experiment on an independently uniform
binary target, with the source's fixed relation and returned witness. -/
namespace OwfCommit.V19CHVPhysicalTarget

open ClassicalInteraction InteractiveHashing Matrix NativeSenderOpening ProverInstruments
open SourceRootReadout SourceStopExecution V19HeavyParentInstrument
open V19PublicKey V19OperationalPooledCHV V19CHVPrefixExecution V19CHVGlobalPadding
open V19CHVBranchTransport V19CHVScheduleComparison V19CHVTerminalTrace
open V19CHVRelationGame
open scoped Classical ENNReal
noncomputable section

attribute [local instance] nodeFintype
attribute [local irreducible] V19Grid.schedule
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open private OwfCommit.V19CHVOutputOracle.Memory OwfCommit.V19CHVOutputOracle.Report from V19CHVOutputOracle
open private OwfCommit.V19CHVIdealStrategy.targetFor from V19CHVIdealStrategy
open private OwfCommit.V19CHVPaperEndpoint.q_pos OwfCommit.V19CHVPaperEndpoint.eta_le from V19CHVPaperEndpoint
open private OwfCommit.V19CHVAdaptiveEndpoint.run_linear_test OwfCommit.V19CHVAdaptiveEndpoint.run_measurement_score
  OwfCommit.V19CHVAdaptiveEndpoint.bind_real from V19CHVAdaptiveEndpoint
open private OwfCommit.V19CHVLeafScore.branchOperator_effect from V19CHVLeafScore
open private OwfCommit.SourceRootReadout.trace_unitReference from SourceRootReadout

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "m₀" => (V19SourceExtraction.pivots n (D n))
local notation "k₀" => (V19Parameters.output n 0)
local notation "q₀" => (V19SourceExtraction.labelWidth n (D n))
local notation "d₀" => (X.recorder.circuit.memory)
local notation "memType" => (OwfCommit.V19CHVOutputOracle.Memory X c)
local notation "Raw" => (OwfCommit.V19CHVOutputOracle.Report (contexts := contexts) X)
local notation "P₀" => (V19OperationalPooledCHV.program X c j context)

/-- Complete the untouched honest tail and make the original paired
output call using the reached stop and recorder memory. -/
def pairedOutput (i : Fin contexts) (pick : Pick X) (memory : memType) :
    Option (V19CHVQueryStrategy.Stop X) → Program (Option Raw) d₀ :=
  V19CHVQueryStrategy.pairedAtStop X c j context (i,pick) memory

def returnedWitness (y : Bits q₀) (report : Option Raw) :=
  extract y (encode (P₀).index report)

def witnessTest (y : Bits q₀) (report : Option Raw) : Bool :=
  (returnedWitness X c j context y report).any (relation P₀ y)

@[simp] theorem witnessTest_abort (y : Bits q₀) : witnessTest X c j context y none = false := rfl

variable (θ : ℝ) (pos : 0 < θ) (small : θ ≤ 1/2)
local notation "η" => (θ / q₀)
local notation "hp" => (div_pos pos (OwfCommit.V19CHVPaperEndpoint.q_pos normal))
local notation "hu" => (OwfCommit.V19CHVPaperEndpoint.eta_le θ pos small normal)

variable (cut : Fin (V19SourceExtraction.pivots n (D n)+1))
local notation "w₀" => (k₀+(m₀-cut.val))
local notation "Out" => (PublicTranscript cut.val w₀ × Coord X)
local notation "K₀" => (V19CHVPaperEndpoint.atDepth X c j θ pos small cut)
local notation "prep" => (V19CHVSourceInput.selectedProgram X c j)
local notation "initial" => (X.recorder.circuit.initial)

private def readout (i : Fin contexts) (pick : Pick X) (memory : memType)
    (accept : Option Raw → Bool) (s : Option (V19CHVQueryStrategy.Stop X)) : Instrument Bool d₀ :=
  readGood (pairedOutput X c j context i pick memory s) accept

private theorem readout_abort (i : Fin contexts) (pick : Pick X) (memory : memType)
    (accept : Option Raw → Bool) (abort : accept none = false) (ρ : JointOperator d₀ 1) :
    ((readout X c j context i pick memory accept none).branch true ρ).trace = 0 := by
  rw [readout,trace_readGood]
  apply Finset.sum_eq_zero
  intro path _
  change (if accept none = true then _ else _) = _
  simp only [abort,Bool.false_eq_true,ite_false]

/-- Apply the public adaptive schedule to arbitrary target bits. Its
terminal effect scores a test of the output of the target-blind call. -/
def eventEffect (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀)
    (pick : Pick X) (ctrl : Coord X) (memory : memType) (accept : Option Raw → Bool) :=
  V19CHVPublicSchedule.effect (selectedRows X c j pick) (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
    η hp hu (V19CHVHistoryEffect.terminal (selectedRows X c j pick) fun result =>
      readEffect (readout X c j context i pick memory accept (some ⟨cut,result⟩)) true)
    cut.val (V19CHVPublicSchedule.Plan.fromChoice s) [] (OwfCommit.V19CHVIdealStrategy.targetFor cut y)

def eventScore (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀)
    (pick : Pick X) (ctrl : Coord X) (memory : memType) (accept : Option Raw → Bool) :
    Operator d₀ →ₗ[ℂ] ℂ :=
  let J : Matrix (Global (selectedRows X c j pick) cut.val w₀ 0 ctrl) (Fin d₀) ℂ :=
    V19CHVRetainedTag.bankInjection (selectedRows X c j pick) (fun _ => 0)
  let E := eventEffect X c j context θ pos small cut s i y pick ctrl memory accept
  { toFun ρ := (E * embed J ρ).trace
    map_add' ρ σ := by simp only [embed,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
    map_smul' x ρ := by
      simp only [embed,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,RingHom.id_apply] }

private theorem eventScore_eq_native (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀)
    (pick : Pick X) (ctrl : Coord X) (memory : memType) (accept : Option Raw → Bool)
    (abort : accept none = false) (ρ : Operator d₀) :
    eventScore X c j context θ pos small cut s i y pick ctrl memory accept ρ =
      score (K₀ s i y pick ctrl) (measurementTest (readout X c j context i pick memory accept) true)
        (unitReference ρ) := by
  let J := readout X c j context i pick memory accept
  let R : Option Out → Instrument Bool d₀ := J ∘ Option.map (fun result => ⟨cut,result⟩)
  let T : Out → Operator d₀ := fun result => readEffect (J (some ⟨cut,result⟩)) true
  have fail : measurementTest (r := 1) R true none = 0 := by
    ext σ : 1
    exact readout_abort X c j context i pick memory accept abort σ
  have terminalTest : (fun out => V19CHVAdaptiveComparison.linearScore (T out)) =
      V19CHVNativeSchedule.nativeTest (measurementTest R true) := by
    funext out
    ext σ : 1
    change (readEffect (J (some ⟨cut,out⟩)) true * σ).trace =
      ((J (some ⟨cut,out⟩)).branch true (unitReference σ)).trace
    rw [unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference,
      OwfCommit.V19CHVLeafScore.branchOperator_effect]
  change ((V19CHVPublicSchedule.effect (selectedRows X c j pick) (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
    η hp hu (V19CHVHistoryEffect.terminal (selectedRows X c j pick) T) cut.val
    (V19CHVPublicSchedule.Plan.fromChoice s) [] (OwfCommit.V19CHVIdealStrategy.targetFor cut y)) *
    embed (V19CHVRetainedTag.bankInjection (selectedRows X c j pick) (fun _ => 0)) ρ).trace = _
  rw [V19CHVAdaptiveComparison.branch,terminalTest,V19CHVNativeSchedule.branchScore_eq
    _ _ _ _ _ _ _ _ _ _ _ fail,V19CHVNativeSchedule.selected_nodes]
  rfl

private theorem eventScore_eq_local (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀)
    (pick : Pick X) (ctrl : Coord X) (memory : memType) (accept : Option Raw → Bool)
    (abort : accept none = false) (ρ : State d₀) :
    (eventScore X c j context θ pos small cut s i y pick ctrl memory accept ρ.density).re =
      ((((K₀ s i y pick ctrl).run ρ).bind fun (out,σ) =>
        (V19CHVJointOracle.labels (pairedOutput X c j context i pick memory out) σ).map accept) true).toReal := by
  rw [eventScore_eq_native X c j context θ pos small cut s i y pick ctrl memory accept abort]
  simp_rw [← law_readGood]
  exact (OwfCommit.V19CHVAdaptiveEndpoint.run_measurement_score
    (K₀ s i y pick ctrl) ρ (readout X c j context i pick memory accept)).symm

/-- Score an event after preparing the native sender and retaining its
unnormalized memory on each preparation branch. -/
def preparedEventScore (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀)
    (accept : Option Raw → Bool) : ℝ :=
  (∑ path : (prep).Path,
    match (prep).report path with
    | some (pick,some (t,ctrl,memory)) =>
      eventScore X c j context θ pos small cut s i y pick (t,ctrl) memory accept
        (branchOperator (prep).instrument path (initial).density)
    | _ => 0).re

/-- Every event rejecting abort has the same mass under the public
schedule and the original returned paired report, for each target. -/
theorem preparedEventScore_eq (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀)
    (accept : Option Raw → Bool) (abort : accept none = false) :
    preparedEventScore X c j context θ pos small cut s i y accept =
      (((V19CHVUniformTarget.outputLaw X c j context (K₀ s) i y).map accept) true).toReal := by
  have abortMass : (((PMF.pure (none : Option Raw)).map accept) true).toReal = 0 := by
    rw [PMF.pure_map,abort]
    simp
  unfold V19CHVUniformTarget.outputLaw
  rw [PMF.map_bind,OwfCommit.V19CHVAdaptiveEndpoint.run_linear_test (prep) (initial) _
    (fun a => match a with
      | some (pick,some (t,ctrl,memory)) => eventScore X c j context θ pos small cut s i y pick (t,ctrl) memory accept
      | _ => 0)]
  · unfold preparedEventScore
    apply congrArg Complex.re
    apply Finset.sum_congr rfl
    intro path _
    rcases (prep).report path with _ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩ <;> rfl
  · rintro (_ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩) σ
    · exact abortMass
    · exact abortMass
    · rw [PMF.map_bind]
      exact (eventScore_eq_local X c j context θ pos small cut s i y pick (t,ctrl) memory accept abort σ).symm

def witnessScore (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀) : ℝ :=
  preparedEventScore X c j context θ pos small cut s i y (witnessTest X c j context y)

theorem witnessScore_eq_test (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀) :
    witnessScore X c j context θ pos small cut s i y =
      ((V19CHVUniformTarget.test X c j context (K₀ s) i y) true).toReal := by
  rw [witnessScore,preparedEventScore_eq X c j context θ pos small cut s i y _ (witnessTest_abort X c j context y),
    V19CHVUniformTarget.test,V19CHVUniformTarget.returned,PMF.map_comp]
  rfl

/-- The public context, uniformly sampled binary target, and strategy
index are separate draws made before scoring the returned witness. -/
def uniformProbabilityAt : ℝ :=
  ∑ s : Fin (cut.val+1), ((PMF.uniformOfFintype (Fin (cut.val+1))) s).toReal *
    ∑ i, (context i).toReal * ∑ y : Bits q₀, ((PMF.uniformOfFintype (Bits q₀)) y).toReal *
      witnessScore X c j context θ pos small cut s i y

theorem uniformProbabilityAt_eq :
    uniformProbabilityAt X c j context θ pos small cut =
      (((PMF.uniformOfFintype (Fin (cut.val+1))).bind
        (V19CHVStrategyCoins.trial X c j context K₀)) true).toReal := by
  simp only [uniformProbabilityAt,V19CHVStrategyCoins.trial,OwfCommit.V19CHVAdaptiveEndpoint.bind_real,
    witnessScore_eq_test]

theorem witnessScore_seed (s : Fin (cut.val+1))
    (v : (Schedule (normal := normal) c j context).Context) :
    witnessScore X c j context θ pos small cut s v.1
      (V19CHVPrefixExecution.target (b := b) c j context v) =
      V19CHVAdaptiveEndpoint.preparedScore X c j context θ pos small cut s v := by
  rw [witnessScore_eq_test,V19CHVUniformTarget.test_eq]
  exact (V19CHVAdaptiveEndpoint.preparedScore_eq X c j context θ pos small cut
    (V19AdaptiveTheorem.agreement X c j context θ pos small cut) s v).symm

theorem uniformProbabilityAt_eq_physical :
    uniformProbabilityAt X c j context θ pos small cut =
      V19CHVAdaptiveEndpoint.physicalProbability X c j context θ pos small cut := by
  rw [uniformProbabilityAt_eq]
  exact (V19CHVAdaptiveEndpoint.physicalProbability_eq X c j context θ pos small cut
    (V19AdaptiveTheorem.agreement X c j context θ pos small cut)).symm

section Fixed

variable (cfg : V19CHVDiscreteCut.Parameters) (a : ℕ)
local notation "integerCut" => (V19CHVDiscreteCut.depth m₀ n a cfg.cutoff)

def uniformPhysicalProbability : ℝ :=
  uniformProbabilityAt X c j context cfg.coin cfg.positive_real cfg.half_real integerCut

theorem uniformPhysicalProbability_eq :
    uniformPhysicalProbability X c j context cfg a = V19CHVAdaptiveEndpoint.fixedPhysicalProbability X c j context cfg a :=
  uniformProbabilityAt_eq_physical X c j context cfg.coin cfg.positive_real cfg.half_real integerCut

theorem uniformPhysicalProbability_eq_paper :
    uniformPhysicalProbability X c j context cfg a = V19CHVPaperEndpoint.fixedProbability X c j context cfg a :=
  (uniformPhysicalProbability_eq X c j context cfg a).trans (V19AdaptiveTheorem.fixedProbability X c j context cfg a)

end Fixed

section Paper

open V19NativeCHVCompiler
open private OwfCommit.V19PaperInterpreter.Native from V19PaperInterpreter
open private OwfCommit.V19FixedCHVEndpoint.extractionDenominator from V19FixedCHVEndpoint

variable (J : Interpreter) (p : J.Program) (signBit : Bool) (k a : ℕ) (C : ℕ+)
  (reflection : Reflection (I := I) (f := f) J p) (cfg : V19CHVDiscreteCut.Parameters)

local notation "paperNative" => (OwfCommit.V19PaperInterpreter.Native J p signBit k a C reflection)
local notation "pointLaw" => (PMF.pure (0 : Fin 1))

/-- The per-copy quantitative input for the public gates, expressed at
an independent uniform target and scored on the returned witness. -/
def Estimate : Prop := ∀ n' (h : (V19Grid.schedule I.wire f).normal n' = true) c' j',
  let ε := inversePower n' a / 2
  ε < V19CHVUniformTarget.honest (paperNative n' h) c' j' pointLaw →
    ε^2 / OwfCommit.V19FixedCHVEndpoint.extractionDenominator (d := D) (n := n') C ≤
      uniformPhysicalProbability (paperNative n' h) c' j' pointLaw cfg a

theorem estimate_iff : Estimate J p signBit k a C reflection cfg ↔
    V19CHVAdaptiveEndpoint.Estimate J p signBit k a C reflection cfg := by
  simp only [Estimate,V19CHVAdaptiveEndpoint.Estimate,uniformPhysicalProbability_eq]

end Paper
end
end OwfCommit.V19CHVPhysicalTarget
