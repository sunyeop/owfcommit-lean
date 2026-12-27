import OwfCommit.Extraction.CHV.JoinedHonest
import OwfCommit.Extraction.CHV.JointOutput

/-! The same normalized padded sender realizes the honest opening game
and the independently targeted ideal extraction game at the same cut. -/
namespace OwfCommit.CHVCommonGame

open ClassicalInteraction Matrix ProverInstruments HeavyParentInstrument
open PublicHashKey OperationalPooledCHV CHVPrefixExecution CHVGlobalPadding
open CHVBranchTransport CHVSetupBound CHVBlockwise SourceRootReadout SourceStopExecution
open scoped Classical

noncomputable section

attribute [local instance] nodeFintype
attribute [local irreducible] ProtocolGrid.schedule
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open private OwfCommit.CHVSetupBound.LiveSetup OwfCommit.CHVSetupBound.liveSetup
  OwfCommit.CHVSetupBound.senderAt OwfCommit.CHVSetupBound.injectionAt
  OwfCommit.CHVSetupBound.terminalAt OwfCommit.CHVSetupBound.commonLayout
  OwfCommit.CHVSetupBound.abortSender from OwfCommit.Extraction.CHV.SetupBound
open private OwfCommit.CHVOutputOracle.Memory from OwfCommit.Extraction.CHV.OutputOracle
open private OwfCommit.CHVPaddedRead.coords OwfCommit.CHVPaddedRead.represent
  OwfCommit.CHVPaddedRead.represent_mul from OwfCommit.Extraction.CHV.PaddedRead
open private OwfCommit.CHVIdealStrategy.targetFor from OwfCommit.Extraction.CHV.IdealStrategy
open private OwfCommit.CHVPaperEndpoint.q_pos OwfCommit.CHVPaperEndpoint.eta_le from OwfCommit.Extraction.CHV.PaperEndpoint

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "prep" => CHVSourceInput.selectedProgram X c j
local notation "d₀" => X.recorder.circuit.memory
local notation "w₀" => ThresholdParameters.output n 0 + (TreeSourceExtraction.pivots n (D n)-cut.val)
local notation "q₀" => TreeSourceExtraction.labelWidth n (D n)
local notation "Init" => X.recorder.circuit.initial
local notation "P₀" => OperationalPooledCHV.program X c j context
local notation "rows₀" => selectedRows X c j
local notation "setup₀" => OwfCommit.CHVSetupBound.LiveSetup X c
local notation "layout₀" => OwfCommit.CHVSetupBound.commonLayout X c j cut

private def honestScore (i : Fin contexts) : ℝ :=
  (CHVJoinedHonest.effect (selectedSender X c j cut) w₀ 0
    (fun H => (CHVJointOutput.terminalOutput X c j cut context i H).coarse (P₀).openingScore)
    cut.val [] * (selectedState X c j cut).density).trace.re

/-- Run honest rows on the common sender and score both openings after
the original paired call. -/
def honestProbability : ℝ := ∑ i : Fin contexts, (context i).toReal * honestScore X c j cut context i

private def publicScore (i : Fin contexts) (pick : Pick X) (ctrl : Coord X)
    (memory : OwfCommit.CHVOutputOracle.Memory X c) (ρ : Operator d₀) : ℂ :=
  (CHVPublicHonest.effect (rows₀ pick) (p := 0) (q := ctrl) (fun out =>
    NativeSenderOpening.readEffect (CHVPublicHonest.cutMeasurement X c j context cut i pick memory (some out)) true)
    cut.val [] * embed (CHVRetainedTag.bankInjection (rows₀ pick) (fun _ => 0)) ρ).trace

private theorem scoreAt (i : Fin contexts) (a : Option setup₀) (ρ : Operator d₀) :
    (CHVJoinedHonest.effect (OwfCommit.CHVSetupBound.senderAt X c j cut a) w₀ 0
      (fun H => OwfCommit.CHVSetupBound.terminalAt X c j cut context i (P₀).openingScore H a) cut.val [] *
      embed (OwfCommit.CHVSetupBound.injectionAt X c j cut a) ρ).trace =
    a.elim 0 (fun (pick,ctrl,memory) => publicScore X c j cut context i pick ctrl memory ρ) := by
  rcases a with _ | ⟨pick,ctrl,memory⟩
  · change (CHVJoinedHonest.effect (OwfCommit.CHVSetupBound.abortSender d₀) w₀ 0 (fun _ => 0) cut.val [] *
      embed _ ρ).trace = 0
    rw [CHVJoinedHonest.effect_zero, Matrix.zero_mul, Matrix.trace_zero]
  let L := rows₀ pick
  let G := Global L cut.val w₀ 0 ctrl
  let axes := OwfCommit.CHVPaddedRead.coords L (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
  let rep := OwfCommit.CHVPaddedRead.represent L (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
  let T := fun out => NativeSenderOpening.readEffect
    (CHVPublicHonest.cutMeasurement X c j context cut i pick memory (some out)) true
  let J : Matrix G (Fin d₀) ℂ := CHVRetainedTag.bankInjection L (fun _ => 0)
  have state : embed (J.submatrix axes id) ρ = rep (embed J ρ) := by
    symm
    change ((J * ρ) * Jᴴ).submatrix axes axes = _
    rw [← Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl _) axes,
      ← Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl _) (Equiv.refl _)]
    rfl
  change (CHVJoinedHonest.effect (publicSender L (r := cut.val) (k := w₀) (p := 0) (q := ctrl)) w₀ 0
    (fun H => rep (CHVHistoryEffect.terminal L T H)) cut.val [] * embed (J.submatrix axes id) ρ).trace =
    (CHVPublicHonest.effect L (p := 0) (q := ctrl) T cut.val [] * embed J ρ).trace
  rw [CHVJoinedHonest.public_effect, state, ← OwfCommit.CHVPaddedRead.represent_mul]
  exact axes.sum_comp (fun x : G => (CHVPublicHonest.effect L (p := 0) (q := ctrl) T cut.val [] * embed J ρ) x x)

private theorem publicScore_weight (i : Fin contexts) (pick : Pick X) (ctrl : Coord X)
    (memory : OwfCommit.CHVOutputOracle.Memory X c) (path : (prep).Path) :
    (publicScore X c j cut context i pick ctrl memory (branchOperator (prep).instrument path (Init).density)).re =
      (Quantum.law (prep).instrument Init path).toReal * CHVPublicHonest.cutScore X c j context cut i pick memory ctrl
        (Quantum.posterior (prep).instrument Init path) := by
  rw [show branchOperator (prep).instrument path (Init).density =
    (Quantum.law (prep).instrument Init path).toReal • (Quantum.posterior (prep).instrument Init path).density from
      (Quantum.posterior_weight (prep).instrument Init path).symm]
  simp only [publicScore, embed, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    CHVPublicHonest.cutScore]

theorem honestProbability_eq_cut : honestProbability X c j cut context =
    CHVPublicHonest.honestAtCutProbability X c j context cut := by
  unfold honestProbability CHVPublicHonest.honestAtCutProbability
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold honestScore selectedSender selectedState
  simp only [CHVJointOutput.terminalOutput_coarse X c j cut context i _ (P₀).openingScore (by rfl)]
  rw [CHVJoinedHonest.effect_directSum]
  change (join layout₀ _ * join layout₀ _).trace.re = _
  rw [score_join, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro path _
  rw [scoreAt X c j cut context i]
  unfold OwfCommit.CHVSetupBound.liveSetup
  rcases (prep).report path with _ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩
  · simp
  · simp
  · exact publicScore_weight X c j cut context i pick (t,ctrl) memory path

theorem honestProbability_eq : honestProbability X c j cut context = CHVUniformTarget.honest X c j context :=
  (honestProbability_eq_cut X c j cut context).trans (CHVPublicHonest.honestAtCutProbability_eq X c j context cut)

variable (θ : ℝ) (pos : 0 < θ) (small : θ ≤ 1/2)

private def extractionScore (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀) : ℝ :=
  ((selectedSender X c j cut).effect (θ / q₀) (div_pos pos (OwfCommit.CHVPaperEndpoint.q_pos normal))
    (OwfCommit.CHVPaperEndpoint.eta_le θ pos small normal) w₀ 0
    (fun H => (CHVJointOutput.terminalOutput X c j cut context i H).coarse (CHVPhysicalTarget.witnessTest X c j context y))
    cut.val (CHVPublicSchedule.Plan.fromChoice s) [] (OwfCommit.CHVIdealStrategy.targetFor cut y) *
    (selectedState X c j cut).density).trace.re

private theorem extractionScore_eq (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀) :
    extractionScore X c j cut context θ pos small s i y = selectedWitnessScore X c j cut context θ pos small s i y := by
  unfold extractionScore selectedWitnessScore
  simp only [CHVJointOutput.terminalOutput_coarse X c j cut context i _
    (CHVPhysicalTarget.witnessTest X c j context y) (CHVPhysicalTarget.witnessTest_abort X c j context y)]

/-- Run the uniform ideal strategy and score its one returned witness on
the same common sender, averaging an independent original target. -/
def extractionProbability : ℝ :=
  ∑ s : Fin (cut.val+1), ((PMF.uniformOfFintype (Fin (cut.val+1))) s).toReal *
    ∑ i, (context i).toReal * ∑ y : Bits q₀, ((PMF.uniformOfFintype (Bits q₀)) y).toReal *
      extractionScore X c j cut context θ pos small s i y

theorem extractionProbability_eq : extractionProbability X c j cut context θ pos small =
    CHVPhysicalTarget.uniformProbabilityAt X c j context θ pos small cut := by
  simpa only [extractionProbability, extractionScore_eq] using selectedUniformScore_eq X c j cut context θ pos small

end
end OwfCommit.CHVCommonGame
