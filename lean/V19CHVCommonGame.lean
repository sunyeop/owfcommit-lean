import V19CHVJoinedHonest
import V19CHVJointOutput

/-! The same normalized padded sender realizes the honest opening game
and the independently targeted ideal extraction game at the same cut. -/
namespace OwfCommit.V19CHVCommonGame

open ClassicalInteraction Matrix ProverInstruments V19HeavyParentInstrument
open V19PublicKey V19OperationalPooledCHV V19CHVPrefixExecution V19CHVGlobalPadding
open V19CHVBranchTransport V19CHVSetupBound V19CHVBlockwise SourceRootReadout SourceStopExecution
open scoped Classical

noncomputable section

attribute [local instance] nodeFintype
attribute [local irreducible] V19Grid.schedule
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open private OwfCommit.V19CHVSetupBound.LiveSetup OwfCommit.V19CHVSetupBound.liveSetup
  OwfCommit.V19CHVSetupBound.senderAt OwfCommit.V19CHVSetupBound.injectionAt
  OwfCommit.V19CHVSetupBound.terminalAt OwfCommit.V19CHVSetupBound.commonLayout
  OwfCommit.V19CHVSetupBound.abortSender from V19CHVSetupBound
open private OwfCommit.V19CHVOutputOracle.Memory from V19CHVOutputOracle
open private OwfCommit.V19CHVPaddedRead.coords OwfCommit.V19CHVPaddedRead.represent
  OwfCommit.V19CHVPaddedRead.represent_mul from V19CHVPaddedRead
open private OwfCommit.V19CHVIdealStrategy.targetFor from V19CHVIdealStrategy
open private OwfCommit.V19CHVPaperEndpoint.q_pos OwfCommit.V19CHVPaperEndpoint.eta_le from V19CHVPaperEndpoint

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  (cut : Fin (V19SourceExtraction.pivots n (D n)+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "prep" => V19CHVSourceInput.selectedProgram X c j
local notation "d₀" => X.recorder.circuit.memory
local notation "w₀" => V19Parameters.output n 0 + (V19SourceExtraction.pivots n (D n)-cut.val)
local notation "q₀" => V19SourceExtraction.labelWidth n (D n)
local notation "Init" => X.recorder.circuit.initial
local notation "P₀" => V19OperationalPooledCHV.program X c j context
local notation "rows₀" => selectedRows X c j
local notation "setup₀" => OwfCommit.V19CHVSetupBound.LiveSetup X c
local notation "layout₀" => OwfCommit.V19CHVSetupBound.commonLayout X c j cut

private def honestScore (i : Fin contexts) : ℝ :=
  (V19CHVJoinedHonest.effect (selectedSender X c j cut) w₀ 0
    (fun H => (V19CHVJointOutput.terminalOutput X c j cut context i H).coarse (P₀).openingScore)
    cut.val [] * (selectedState X c j cut).density).trace.re

/-- Run honest rows on the common sender and score both openings after
the original paired call. -/
def honestProbability : ℝ := ∑ i : Fin contexts, (context i).toReal * honestScore X c j cut context i

private def publicScore (i : Fin contexts) (pick : Pick X) (ctrl : Coord X)
    (memory : OwfCommit.V19CHVOutputOracle.Memory X c) (ρ : Operator d₀) : ℂ :=
  (V19CHVPublicHonest.effect (rows₀ pick) (p := 0) (q := ctrl) (fun out =>
    NativeSenderOpening.readEffect (V19CHVPublicHonest.cutMeasurement X c j context cut i pick memory (some out)) true)
    cut.val [] * embed (V19CHVRetainedTag.bankInjection (rows₀ pick) (fun _ => 0)) ρ).trace

private theorem scoreAt (i : Fin contexts) (a : Option setup₀) (ρ : Operator d₀) :
    (V19CHVJoinedHonest.effect (OwfCommit.V19CHVSetupBound.senderAt X c j cut a) w₀ 0
      (fun H => OwfCommit.V19CHVSetupBound.terminalAt X c j cut context i (P₀).openingScore H a) cut.val [] *
      embed (OwfCommit.V19CHVSetupBound.injectionAt X c j cut a) ρ).trace =
    a.elim 0 (fun (pick,ctrl,memory) => publicScore X c j cut context i pick ctrl memory ρ) := by
  rcases a with _ | ⟨pick,ctrl,memory⟩
  · change (V19CHVJoinedHonest.effect (OwfCommit.V19CHVSetupBound.abortSender d₀) w₀ 0 (fun _ => 0) cut.val [] *
      embed _ ρ).trace = 0
    rw [V19CHVJoinedHonest.effect_zero, Matrix.zero_mul, Matrix.trace_zero]
  let L := rows₀ pick
  let G := Global L cut.val w₀ 0 ctrl
  let axes := OwfCommit.V19CHVPaddedRead.coords L (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
  let rep := OwfCommit.V19CHVPaddedRead.represent L (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
  let T := fun out => NativeSenderOpening.readEffect
    (V19CHVPublicHonest.cutMeasurement X c j context cut i pick memory (some out)) true
  let J : Matrix G (Fin d₀) ℂ := V19CHVRetainedTag.bankInjection L (fun _ => 0)
  have state : embed (J.submatrix axes id) ρ = rep (embed J ρ) := by
    symm
    change ((J * ρ) * Jᴴ).submatrix axes axes = _
    rw [← Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl _) axes,
      ← Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl _) (Equiv.refl _)]
    rfl
  change (V19CHVJoinedHonest.effect (publicSender L (r := cut.val) (k := w₀) (p := 0) (q := ctrl)) w₀ 0
    (fun H => rep (V19CHVHistoryEffect.terminal L T H)) cut.val [] * embed (J.submatrix axes id) ρ).trace =
    (V19CHVPublicHonest.effect L (p := 0) (q := ctrl) T cut.val [] * embed J ρ).trace
  rw [V19CHVJoinedHonest.public_effect, state, ← OwfCommit.V19CHVPaddedRead.represent_mul]
  exact axes.sum_comp (fun x : G => (V19CHVPublicHonest.effect L (p := 0) (q := ctrl) T cut.val [] * embed J ρ) x x)

private theorem publicScore_weight (i : Fin contexts) (pick : Pick X) (ctrl : Coord X)
    (memory : OwfCommit.V19CHVOutputOracle.Memory X c) (path : (prep).Path) :
    (publicScore X c j cut context i pick ctrl memory (branchOperator (prep).instrument path (Init).density)).re =
      (Quantum.law (prep).instrument Init path).toReal * V19CHVPublicHonest.cutScore X c j context cut i pick memory ctrl
        (Quantum.posterior (prep).instrument Init path) := by
  rw [show branchOperator (prep).instrument path (Init).density =
    (Quantum.law (prep).instrument Init path).toReal • (Quantum.posterior (prep).instrument Init path).density from
      (Quantum.posterior_weight (prep).instrument Init path).symm]
  simp only [publicScore, embed, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    V19CHVPublicHonest.cutScore]

theorem honestProbability_eq_cut : honestProbability X c j cut context =
    V19CHVPublicHonest.honestAtCutProbability X c j context cut := by
  unfold honestProbability V19CHVPublicHonest.honestAtCutProbability
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold honestScore selectedSender selectedState
  simp only [V19CHVJointOutput.terminalOutput_coarse X c j cut context i _ (P₀).openingScore (by rfl)]
  rw [V19CHVJoinedHonest.effect_directSum]
  change (join layout₀ _ * join layout₀ _).trace.re = _
  rw [score_join, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro path _
  rw [scoreAt X c j cut context i]
  unfold OwfCommit.V19CHVSetupBound.liveSetup
  rcases (prep).report path with _ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩
  · simp
  · simp
  · exact publicScore_weight X c j cut context i pick (t,ctrl) memory path

theorem honestProbability_eq : honestProbability X c j cut context = V19CHVUniformTarget.honest X c j context :=
  (honestProbability_eq_cut X c j cut context).trans (V19CHVPublicHonest.honestAtCutProbability_eq X c j context cut)

variable (θ : ℝ) (pos : 0 < θ) (small : θ ≤ 1/2)

private def extractionScore (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀) : ℝ :=
  ((selectedSender X c j cut).effect (θ / q₀) (div_pos pos (OwfCommit.V19CHVPaperEndpoint.q_pos normal))
    (OwfCommit.V19CHVPaperEndpoint.eta_le θ pos small normal) w₀ 0
    (fun H => (V19CHVJointOutput.terminalOutput X c j cut context i H).coarse (V19CHVPhysicalTarget.witnessTest X c j context y))
    cut.val (V19CHVPublicSchedule.Plan.fromChoice s) [] (OwfCommit.V19CHVIdealStrategy.targetFor cut y) *
    (selectedState X c j cut).density).trace.re

private theorem extractionScore_eq (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀) :
    extractionScore X c j cut context θ pos small s i y = selectedWitnessScore X c j cut context θ pos small s i y := by
  unfold extractionScore selectedWitnessScore
  simp only [V19CHVJointOutput.terminalOutput_coarse X c j cut context i _
    (V19CHVPhysicalTarget.witnessTest X c j context y) (V19CHVPhysicalTarget.witnessTest_abort X c j context y)]

/-- Run the uniform ideal strategy and score its one returned witness on
the same common sender, averaging an independent original target. -/
def extractionProbability : ℝ :=
  ∑ s : Fin (cut.val+1), ((PMF.uniformOfFintype (Fin (cut.val+1))) s).toReal *
    ∑ i, (context i).toReal * ∑ y : Bits q₀, ((PMF.uniformOfFintype (Bits q₀)) y).toReal *
      extractionScore X c j cut context θ pos small s i y

theorem extractionProbability_eq : extractionProbability X c j cut context θ pos small =
    V19CHVPhysicalTarget.uniformProbabilityAt X c j context θ pos small cut := by
  simpa only [extractionProbability, extractionScore_eq] using selectedUniformScore_eq X c j cut context θ pos small

end
end OwfCommit.V19CHVCommonGame
