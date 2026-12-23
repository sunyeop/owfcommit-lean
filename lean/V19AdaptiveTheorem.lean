import V19CHVAdaptiveComparison
import V19CHVAdaptiveEndpoint

/-! The physical public-history CHV experiment can be used directly at
the manuscript's two theorem entry points. The equality of its score
with the native experiment is proved for every cut and strategy. -/
namespace OwfCommit.V19AdaptiveTheorem
open ClassicalInteraction InteractiveHashing V19PublicKey V19OperationalPooledCHV V19CHVPrefixExecution
open V19CHVAdaptiveEndpoint V19CHVBranchTransport V19CHVGlobalPadding NativeSenderOpening
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
attribute [local irreducible] V19Grid.schedule
open private OwfCommit.V19CHVIdealStrategy.targetFor from V19CHVIdealStrategy
open private OwfCommit.V19CHVPaperEndpoint.q_pos OwfCommit.V19CHVPaperEndpoint.eta_le from V19CHVPaperEndpoint

section Native
variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1)) (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts)) (θ : ℝ) (pos : 0 < θ) (small : θ ≤ 1/2)
  (cut : Fin (V19SourceExtraction.pivots n (D n)+1))

theorem agreement : AgreeAtDepth X c j context θ pos small cut := by
  intro s v pick ctrl memory ρ
  let T := fun result => readEffect (V19CHVTerminalTrace.terminal X c j context v pick memory (some ⟨cut,result⟩)) true
  let z := OwfCommit.V19CHVIdealStrategy.targetFor cut (V19CHVPrefixExecution.target (b := b) c j context v)
  let η := θ / (V19SourceExtraction.labelWidth n (D n) : ℝ)
  have hp : 0 < η := div_pos pos (OwfCommit.V19CHVPaperEndpoint.q_pos normal)
  have hu : η ≤ 1/2 := OwfCommit.V19CHVPaperEndpoint.eta_le θ pos small normal
  have full := V19CHVAdaptiveComparison.branch (q := ctrl) (p := 0) (selectedRows X c j pick) η hp hu T s z ρ
  change (physicalEffect X c j context θ pos small cut s v pick ctrl memory * embed _ ρ).trace = _
  rw [physicalEffect_eq]
  exact full

theorem fixedProbability (cfg : V19CHVDiscreteCut.Parameters) (a : ℕ) :
    fixedPhysicalProbability X c j context cfg a = V19CHVPaperEndpoint.fixedProbability X c j context cfg a :=
  fixedPhysicalProbability_eq X c j context cfg a (agreement X c j context cfg.coin cfg.positive_real cfg.half_real _)
end Native

section Paper
open V19NativeCHVCompiler
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} (J : Interpreter) (p : J.Program) (sign : Bool) (k a : ℕ)
  (C : ℕ+) (reflection : Reflection (I := I) (f := f) J p) (cfg : V19CHVDiscreteCut.Parameters)

theorem estimate (bound : V19CHVAdaptiveEndpoint.Estimate J p sign k a C reflection cfg) :
    V19PaperInterpreter.Estimate J p sign k a C reflection cfg :=
  estimate_to_paper J p sign k a C reflection cfg (fun _ _ _ _ =>
    agreement _ _ _ _ cfg.coin cfg.positive_real cfg.half_real _) bound

variable (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (quantitative : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
    V19CHVAdaptiveEndpoint.Estimate J u sign k a C (reflectionFor u) cfg)

include quantitative in
theorem nativeBound (u : J.Program) (sign : Bool) (k a : ℕ) :
    V19PaperInterpreter.Estimate J u sign k a C (reflectionFor u) cfg :=
  estimate J u sign k a C (reflectionFor u) cfg (quantitative u sign k a)

variable (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
  (estimates : V19FiniteGateCompiler.Estimates) (honest : efficient (V19PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (hash : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M) J reflectionFor (2*C))
  (synth : V19PaperInterpreter.Synthesis (M := M) J C cfg reflectionFor (nativeBound J C cfg reflectionFor quantitative))
local notation "sem" => (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient)
local notation "protocol" => (V19PublicTheorem.protocol I.wire f)

include hf estimates honest width hash synth in
theorem commitment : (sem).uniformClassicalP protocol ∧ PerfectlyCorrect protocol ∧
    StatisticallyHiding (sem).execution protocol ∧ CollapseBinding (sem).execution protocol :=
  V19PaperInterpreter.commitment J C cfg reflectionFor (nativeBound J C cfg reflectionFor quantitative)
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
  V19PaperInterpreter.argument J C cfg reflectionFor (nativeBound J C cfg reflectionFor quantitative)
    hf estimates honest width hash synth front index cost U sound N sim
end Paper
end
end OwfCommit.V19AdaptiveTheorem
