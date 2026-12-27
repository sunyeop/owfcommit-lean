import OwfCommit.Extraction.CHV.PaperEndpoint
import OwfCommit.OneWayness.PooledInverterInstrument
import OwfCommit.Binding.NativePreparedCommitment
import OwfCommit.Protocol.ArgumentRealization

/-! Fix the public CHV parameters and a singleton context for every copy.
The remaining quantitative statement is about an independent binary target
and the full-space ideal oracle. The implementation premise concerns the
finite inverter constructed from these exact same endpoints. -/
namespace OwfCommit.PaperInterpreter
open PublicHashKey NativeSenderOpening NativeCHVCompiler
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 1800

open private OwfCommit.FixedCHVEndpoint.extractionDenominator from OwfCommit.Extraction.CHV.FixedCHVEndpoint

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} (J : Interpreter) (p : J.Program) (sign : Bool) (k a : ℕ)
  (C : ℕ+) (reflection : Reflection (I := I) (f := f) J p)

private abbrev Native (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) :=
  let b := MeasuredCHVFamily.width d a (fun _ => 2*C) n
  (((interpreterSender J p sign k reflection n h).setup b).input b).native

variable (cfg : CHVDiscreteCut.Parameters)

/-- The native oracle's honest and extraction games use the same sender
at the same component, with no arbitrary context probability or strategy. -/
def Estimate : Prop := ∀ n (h : (ProtocolGrid.schedule I.wire f).normal n = true) c j,
  let X := Native J p sign k a C reflection n h
  let ε := inversePower n a / 2
  let law := PMF.pure (0 : Fin 1)
  ε < CHVUniformTarget.honest X c j law →
  ε^2 / OwfCommit.FixedCHVEndpoint.extractionDenominator (d := d) (n := n) C ≤
    CHVPaperEndpoint.fixedProbability X c j law cfg a

variable (bound : Estimate J p sign k a C reflection cfg)

def endpoints : InterpreterEndpoints (I := I) (f := f) J p sign k a (2*C) reflection :=
  fun n h c j => CHVPaperEndpoint.fixedEndpoint (Native J p sign k a C reflection n h) c j
    (PMF.pure (0 : Fin 1)) cfg a C (bound n h c j)

def family := interpreterFamily J p sign k a (2*C) reflection
  (endpoints J p sign k a C reflection cfg bound)

/-- Only synthesis of this actual per-copy experiment is needed. The
pooled output law and its transfer to original OWF success are theorems. -/
theorem implementation (impl : PooledInverterInstrument.Synthesis M
    (PooledInverterInstrument.native (family J p sign k a C reflection cfg bound)).readAt) :
    NativePreparedCommitment.InterpreterRun (I := I) (f := f) (M := M)
      J p sign k a (2*C) reflection :=
  NativePreparedCommitment.InterpreterRun.ofNativeSynthesis J p sign k a (2*C) reflection
    (endpoints J p sign k a C reflection cfg bound) impl

section Manuscript
variable (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
variable (quantitative : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
  Estimate J u sign k a C (reflectionFor u) cfg)

def Synthesis : Prop := ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
  Nonempty (PooledInverterInstrument.Synthesis M
    (PooledInverterInstrument.native (family J u sign k a C (reflectionFor u) cfg
      (quantitative u sign k a))).readAt)

private theorem compiled (synth : Synthesis (M := M) J C cfg reflectionFor quantitative)
    (u : J.Program) (sign : Bool) (k a : ℕ) :
    NativePreparedCommitment.InterpreterRun (I := I) (f := f) (M := M)
      J u sign k a (2*C) (reflectionFor u) := by
  obtain ⟨realization⟩ := synth u sign k a
  exact implementation J u sign k a C (reflectionFor u) cfg (quantitative u sign k a) realization

variable (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
  (estimates : FiniteGateCompiler.Estimates) (honest : efficient (PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (hash : NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M) J reflectionFor (2*C))
  (synth : Synthesis (M := M) J C cfg reflectionFor quantitative)
local notation "sem" => (NativePreparedCommitment.semantics (I := I) (f := f) J efficient)
local notation "protocol" => (PublicTheorem.protocol I.wire f)

include hf estimates honest width hash synth in
theorem commitment : (sem).uniformClassicalP protocol ∧ PerfectlyCorrect protocol ∧
    StatisticallyHiding (sem).execution protocol ∧ CollapseBinding (sem).execution protocol :=
  NativePreparedCommitment.commitment hf estimates honest width (2*C) reflectionFor hash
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
  ArgumentRealization.preparedArgument front hf estimates honest width index (2*C) reflectionFor hash
    (compiled J C cfg reflectionFor quantitative synth) cost U sound N sim
end Manuscript

end
end OwfCommit.PaperInterpreter
