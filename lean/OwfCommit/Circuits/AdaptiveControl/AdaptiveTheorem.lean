import OwfCommit.Extraction.CHV.AdaptiveComparison
import OwfCommit.Extraction.CHV.AdaptiveEndpoint

/-! The physical public-history CHV experiment can be used directly at
the manuscript's two theorem entry points. The equality of its score
with the native experiment is proved for every cut and strategy. -/
namespace OwfCommit.AdaptiveTheorem
open ClassicalInteraction InteractiveHashing PublicHashKey OperationalPooledCHV CHVPrefixExecution
open CHVAdaptiveEndpoint CHVBranchTransport CHVGlobalPadding NativeSenderOpening
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
attribute [local irreducible] ProtocolGrid.schedule
open private OwfCommit.CHVIdealStrategy.targetFor from OwfCommit.Extraction.CHV.IdealStrategy
open private OwfCommit.CHVPaperEndpoint.q_pos OwfCommit.CHVPaperEndpoint.eta_le from OwfCommit.Extraction.CHV.PaperEndpoint

section Native
variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1)) (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts)) (θ : ℝ) (pos : 0 < θ) (small : θ ≤ 1/2)
  (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))

theorem agreement : AgreeAtDepth X c j context θ pos small cut := by
  intro s v pick ctrl memory ρ
  let T := fun result => readEffect (CHVTerminalTrace.terminal X c j context v pick memory (some ⟨cut,result⟩)) true
  let z := OwfCommit.CHVIdealStrategy.targetFor cut (CHVPrefixExecution.target (b := b) c j context v)
  let η := θ / (TreeSourceExtraction.labelWidth n (D n) : ℝ)
  have hp : 0 < η := div_pos pos (OwfCommit.CHVPaperEndpoint.q_pos normal)
  have hu : η ≤ 1/2 := OwfCommit.CHVPaperEndpoint.eta_le θ pos small normal
  have full := CHVAdaptiveComparison.branch (q := ctrl) (p := 0) (selectedRows X c j pick) η hp hu T s z ρ
  change (physicalEffect X c j context θ pos small cut s v pick ctrl memory * embed _ ρ).trace = _
  rw [physicalEffect_eq]
  exact full

theorem fixedProbability (cfg : CHVDiscreteCut.Parameters) (a : ℕ) :
    fixedPhysicalProbability X c j context cfg a = CHVPaperEndpoint.fixedProbability X c j context cfg a :=
  fixedPhysicalProbability_eq X c j context cfg a (agreement X c j context cfg.coin cfg.positive_real cfg.half_real _)
end Native

section Paper
open NativeCHVCompiler
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} (J : Interpreter) (p : J.Program) (sign : Bool) (k a : ℕ)
  (C : ℕ+) (reflection : Reflection (I := I) (f := f) J p) (cfg : CHVDiscreteCut.Parameters)

theorem estimate (bound : CHVAdaptiveEndpoint.Estimate J p sign k a C reflection cfg) :
    PaperInterpreter.Estimate J p sign k a C reflection cfg :=
  estimate_to_paper J p sign k a C reflection cfg (fun _ _ _ _ =>
    agreement _ _ _ _ cfg.coin cfg.positive_real cfg.half_real _) bound

variable (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (quantitative : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
    CHVAdaptiveEndpoint.Estimate J u sign k a C (reflectionFor u) cfg)

include quantitative in
theorem nativeBound (u : J.Program) (sign : Bool) (k a : ℕ) :
    PaperInterpreter.Estimate J u sign k a C (reflectionFor u) cfg :=
  estimate J u sign k a C (reflectionFor u) cfg (quantitative u sign k a)

variable (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
  (estimates : FiniteGateCompiler.Estimates) (honest : efficient (PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (hash : NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M) J reflectionFor (2*C))
  (synth : PaperInterpreter.Synthesis (M := M) J C cfg reflectionFor (nativeBound J C cfg reflectionFor quantitative))
local notation "sem" => (NativePreparedCommitment.semantics (I := I) (f := f) J efficient)
local notation "protocol" => (PublicTheorem.protocol I.wire f)

include hf estimates honest width hash synth in
theorem commitment : (sem).uniformClassicalP protocol ∧ PerfectlyCorrect protocol ∧
    StatisticallyHiding (sem).execution protocol ∧ CollapseBinding (sem).execution protocol :=
  PaperInterpreter.commitment J C cfg reflectionFor (nativeBound J C cfg reflectionFor quantitative)
    hf estimates honest width hash synth

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
include hf estimates honest width hash synth in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (sound : NativeResponseSectors.AttackImplementation front.toReduction U (sem).execution protocol)
    (N : NativePrograms) {G : SimulatorCost.GateSet} (sim : GuessCircuitCost.Backend N G protocol) :
    CertifiedArgument.Conclusion front.toReduction U (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N sim.faithfulDilation
      (SourceSimulator.registerClock front.toReduction sim.clock).time :=
  PaperInterpreter.argument J C cfg reflectionFor (nativeBound J C cfg reflectionFor quantitative)
    hf estimates honest width hash synth front index cost U sound N sim
end Paper
end
end OwfCommit.AdaptiveTheorem
