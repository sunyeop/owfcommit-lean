import V19CHVPaperEndpoint
import V19PooledInverterInstrument
import V19NativePreparedCommitment
import V19Realization

/-! Fix the public CHV parameters and a singleton context for every copy.
The remaining quantitative statement is about an independent binary target
and the full-space ideal oracle. The implementation premise concerns the
finite inverter constructed from these exact same endpoints. -/
namespace OwfCommit.V19PaperInterpreter
open V19PublicKey NativeSenderOpening V19NativeCHVCompiler
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 1800

open private OwfCommit.V19FixedCHVEndpoint.extractionDenominator from V19FixedCHVEndpoint

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} (J : Interpreter) (p : J.Program) (sign : Bool) (k a : ℕ)
  (C : ℕ+) (reflection : Reflection (I := I) (f := f) J p)

private abbrev Native (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) :=
  let b := V19MeasuredCHVFamily.width d a (fun _ => 2*C) n
  (((interpreterSender J p sign k reflection n h).setup b).input b).native

variable (cfg : V19CHVDiscreteCut.Parameters)

/-- The native oracle's honest and extraction games use the same sender
at the same component, with no arbitrary context probability or strategy. -/
def Estimate : Prop := ∀ n (h : (V19Grid.schedule I.wire f).normal n = true) c j,
  let X := Native J p sign k a C reflection n h
  let ε := inversePower n a / 2
  let law := PMF.pure (0 : Fin 1)
  ε < V19CHVUniformTarget.honest X c j law →
  ε^2 / OwfCommit.V19FixedCHVEndpoint.extractionDenominator (d := d) (n := n) C ≤
    V19CHVPaperEndpoint.fixedProbability X c j law cfg a

variable (bound : Estimate J p sign k a C reflection cfg)

def endpoints : InterpreterEndpoints (I := I) (f := f) J p sign k a (2*C) reflection :=
  fun n h c j => V19CHVPaperEndpoint.fixedEndpoint (Native J p sign k a C reflection n h) c j
    (PMF.pure (0 : Fin 1)) cfg a C (bound n h c j)

def family := interpreterFamily J p sign k a (2*C) reflection
  (endpoints J p sign k a C reflection cfg bound)

/-- Only synthesis of this actual per-copy experiment is needed. The
pooled output law and its transfer to original OWF success are theorems. -/
theorem implementation (impl : V19PooledInverterInstrument.Synthesis M
    (V19PooledInverterInstrument.native (family J p sign k a C reflection cfg bound)).readAt) :
    V19NativePreparedCommitment.InterpreterRun (I := I) (f := f) (M := M)
      J p sign k a (2*C) reflection :=
  V19NativePreparedCommitment.InterpreterRun.ofNativeSynthesis J p sign k a (2*C) reflection
    (endpoints J p sign k a C reflection cfg bound) impl

section Manuscript
variable (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
variable (quantitative : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
  Estimate J u sign k a C (reflectionFor u) cfg)

def Synthesis : Prop := ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
  Nonempty (V19PooledInverterInstrument.Synthesis M
    (V19PooledInverterInstrument.native (family J u sign k a C (reflectionFor u) cfg
      (quantitative u sign k a))).readAt)

private theorem compiled (synth : Synthesis (M := M) J C cfg reflectionFor quantitative)
    (u : J.Program) (sign : Bool) (k a : ℕ) :
    V19NativePreparedCommitment.InterpreterRun (I := I) (f := f) (M := M)
      J u sign k a (2*C) (reflectionFor u) := by
  obtain ⟨realization⟩ := synth u sign k a
  exact implementation J u sign k a C (reflectionFor u) cfg (quantitative u sign k a) realization

variable (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
  (estimates : V19FiniteGateCompiler.Estimates) (honest : efficient (V19PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (hash : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M) J reflectionFor (2*C))
  (synth : Synthesis (M := M) J C cfg reflectionFor quantitative)
local notation "sem" => (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient)
local notation "protocol" => (V19PublicTheorem.protocol I.wire f)

include hf estimates honest width hash synth in
theorem commitment : (sem).uniformClassicalP protocol ∧ PerfectlyCorrect protocol ∧
    StatisticallyHiding (sem).execution protocol ∧ CollapseBinding (sem).execution protocol :=
  V19NativePreparedCommitment.commitment hf estimates honest width (2*C) reflectionFor hash
    (compiled J C cfg reflectionFor quantitative synth)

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
  V19Realization.preparedArgument front hf estimates honest width index (2*C) reflectionFor hash
    (compiled J C cfg reflectionFor quantitative synth) cost U sound N sim
end Manuscript

end
end OwfCommit.V19PaperInterpreter
