import OwfCommit.Extraction.CHV.UniformConstant
import OwfCommit.Extraction.CHV.CommonGame

/-! Use the ideal extraction lower bound with a fixed cutoff on one
sender, one initial state, and its honest and extraction experiments. -/
namespace OwfCommit.CHVIdealBound

open ClassicalInteraction PublicHashKey OperationalPooledCHV NativeSenderOpening NativeCHVCompiler
open CHVCommonGame
noncomputable section
attribute [local irreducible] ProtocolGrid.schedule
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

/-- The quantitative input corresponding to the ideal extraction bound.
The cutoff parameters and the positive factor are fixed for the family. -/
def LowerBound (cfg : CHVDiscreteCut.Parameters) (δ : ℝ) : Prop :=
  ∀ {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k b : ℕ}
    (X : Native I f n h sign k b) (a : ℕ) c j,
    let ε := inversePower n a / 2
    let q := TreeSourceExtraction.labelWidth n (d n)
    let cut := CHVDiscreteCut.depth (TreeSourceExtraction.pivots n (d n)) n a cfg.cutoff
    (0 < ThresholdParameters.output n 0 ∧ ThresholdParameters.output n 0 < q) →
    (0 < ε ∧ ε ≤ 1) →
    ε < honestProbability X c j cut (PMF.pure (0 : Fin 1)) →
    δ * (ε^2 / ((2 : ℝ)^(ThresholdParameters.output n 0) * (q : ℝ)^2)) ≤
      extractionProbability X c j cut (PMF.pure (0 : Fin 1)) cfg.coin cfg.positive_real cfg.half_real

open private OwfCommit.CHVUniformConstant.scale from OwfCommit.Extraction.CHV.UniformConstant

theorem publicBound {cfg : CHVDiscreteCut.Parameters} {δ : ℝ}
    (bound : LowerBound (I := I) (f := f) cfg δ) :
    CHVUniformConstant.PublicBound (I := I) (f := f) cfg δ := by
  intro n h sign k b X a c j enough
  let cut := CHVDiscreteCut.depth (TreeSourceExtraction.pivots n (d n)) n a cfg.cutoff
  have ok : inversePower n a / 2 < honestProbability X c j cut (PMF.pure (0 : Fin 1)) := by
    rwa [honestProbability_eq]
  have widths := CHVPaperEndpoint.widths (d := d n) ((ProtocolGrid.normal_iff I.wire f n).mp h)
  have positive := PublicModelAsymptotic.inverse_pos n a
  have atMost := PublicModelAsymptotic.inverse_le_one n a
  have result := bound X a c j widths ⟨by positivity,by linarith⟩ ok
  simpa only [extractionProbability_eq,CHVPhysicalTarget.uniformPhysicalProbability,
    OwfCommit.CHVUniformConstant.scale] using result

/-- Supply the same calibration to the commitment and argument theorems.
No numerical value of the cutoff or of the hidden constant is needed. -/
theorem paper_estimate
    (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧ LowerBound (I := I) (f := f) cfg δ) :
    ∃ (cfg : CHVDiscreteCut.Parameters) (C : ℕ+), ∀ (J : Interpreter) (u : J.Program) (sign : Bool) (k a : ℕ)
      (reflection : Reflection (I := I) (f := f) J u), CHVPhysicalTarget.Estimate J u sign k a C reflection cfg := by
  obtain ⟨cfg,δ,positive,bound⟩ := ideal
  exact ⟨cfg,CHVUniformConstant.commonConstant cfg positive (publicBound bound)⟩


/-- The fixed parameters provided by the ideal estimate. The same choice
is used in the reflection, the inverter and the two conclusions. -/
structure Calibration (I : Index F) (f : FunctionFamily d) where
  cfg : CHVDiscreteCut.Parameters
  constant : ℕ+
  estimate : ∀ (J : Interpreter) (u : J.Program) (sign : Bool) (k a : ℕ)
    (r : Reflection (I := I) (f := f) J u), CHVPhysicalTarget.Estimate J u sign k a constant r cfg

variable (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧ LowerBound (I := I) (f := f) cfg δ)

def calibration : Calibration I f := Classical.choice (show Nonempty (Calibration I f) from by
  obtain ⟨cfg,C,bound⟩ := paper_estimate ideal
  exact ⟨⟨cfg,C,bound⟩⟩)

variable {M : ComputationModel d} (J : Interpreter)
  (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
local notation "cal" => calibration ideal
local notation "bound" => fun (u : J.Program) (sign : Bool) (k a : ℕ) =>
  (cal).estimate J u sign k a (reflectionFor u)
local notation "sem" => (NativePreparedCommitment.semantics (I := I) (f := f) J)
local notation "protocol" => (PublicTheorem.protocol I.wire f)

variable (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
  (estimates : FiniteGateCompiler.Estimates) (honest : efficient (PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (hash : NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M) J reflectionFor (2*(calibration ideal).constant))
  (synth : UniformTargetTheorem.Synthesis (M := M) J (calibration ideal).constant (calibration ideal).cfg reflectionFor
    (fun u sign k a => (calibration ideal).estimate J u sign k a (reflectionFor u)))

include hf estimates honest width hash synth in
theorem commitment : (sem efficient).uniformClassicalP protocol ∧ PerfectlyCorrect protocol ∧
    StatisticallyHiding (sem efficient).execution protocol ∧ CollapseBinding (sem efficient).execution protocol :=
  UniformTargetTheorem.commitment J (cal).constant (cal).cfg reflectionFor bound hf estimates honest width hash synth

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
include hf estimates honest width hash synth in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (sound : NativeResponseSectors.AttackImplementation front.toReduction U (sem efficient).execution protocol)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (sim : GuessCircuitCost.Backend N G protocol) :
    CertifiedArgument.Conclusion front.toReduction U (sem efficient).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N sim.faithfulDilation
      (SourceSimulator.registerClock front.toReduction sim.clock).time :=
  UniformTargetTheorem.argument J (cal).constant (cal).cfg reflectionFor bound hf estimates honest width hash synth
    front index cost U sound N sim

end
end OwfCommit.CHVIdealBound
