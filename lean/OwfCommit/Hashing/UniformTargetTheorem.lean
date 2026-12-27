import OwfCommit.Extraction.CHV.PhysicalTarget

/-! Paper conclusions from the public adaptive estimate with an independent
uniform target and the target-blind paired output. -/
namespace OwfCommit.UniformTargetTheorem

open PublicHashKey NativeSenderOpening NativeCHVCompiler

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} (J : Interpreter) (C : ℕ+) (cfg : CHVDiscreteCut.Parameters)
  (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (quantitative : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
    CHVPhysicalTarget.Estimate J u sign k a C (reflectionFor u) cfg)

include quantitative in
private theorem adaptiveBound (u : J.Program) (sign : Bool) (k a : ℕ) :
    CHVAdaptiveEndpoint.Estimate J u sign k a C (reflectionFor u) cfg :=
  (CHVPhysicalTarget.estimate_iff J u sign k a C (reflectionFor u) cfg).mp (quantitative u sign k a)

local notation "bound" => (adaptiveBound J C cfg reflectionFor quantitative)

/-- Synthesis for the same inverter constructed from the uniform-target
estimate. -/
def Synthesis : Prop :=
  PaperInterpreter.Synthesis (M := M) J C cfg reflectionFor
    (AdaptiveTheorem.nativeBound J C cfg reflectionFor bound)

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
  AdaptiveTheorem.commitment J C cfg reflectionFor bound hf estimates honest width hash synth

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
  AdaptiveTheorem.argument J C cfg reflectionFor bound hf estimates honest width hash synth
    front index cost U sound N sim

end
end OwfCommit.UniformTargetTheorem
