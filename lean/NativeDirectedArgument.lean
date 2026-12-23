import DirectedHamiltonian
import NativeResponseSectors
import V19NativeCHVCompiler

namespace OwfCommit.NativeDirectedArgument

open ArgumentReduction ArgumentTheorem VerifiedSimulation
open private OwfCommit.V19PublicModel.Protocol from V19PublicModel

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : V19PublicKey.Index F}
  {f : FunctionFamily d} {M : ComputationModel d} {B : SenderSemantics}

/-- The v19 argument for the concrete binary directed Hamiltonian relation. -/
theorem directed (hf : IsPostQuantumOWF M f) (S : V19NativeCHVCompiler.Backend I f M B)
    (U : ProverInstruments.Family DirectedHamiltonian.relation)
    (L : NativeResponseSectors.AttackImplementation DirectedHamiltonian.reduction U B.execution
      (OwfCommit.V19PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (backend : GuessCircuitCost.Backend N G (OwfCommit.V19PublicModel.Protocol I f))
    {H : HonestClocks}
    (honest : HonestAccounting DirectedHamiltonian.reduction (OwfCommit.V19PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion DirectedHamiltonian.reduction U B.execution H
      (OwfCommit.V19PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock DirectedHamiltonian.reduction backend.clock).time :=
  V19NativeCHVCompiler.argument DirectedHamiltonian.reduction hf S U L.compile N backend honest

/-- The v19 argument composed with an external binary directed-Hamiltonian
front end. The supplied front end provides the public encoding and the
witness translation for its source relation. -/
theorem argument {R : Relation} (front : DirectedHamiltonian.BinaryCompiler R)
    (hf : IsPostQuantumOWF M f) (S : V19NativeCHVCompiler.Backend I f M B)
    (U : ProverInstruments.Family R)
    (L : NativeResponseSectors.AttackImplementation front.toReduction U B.execution
      (OwfCommit.V19PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (backend : GuessCircuitCost.Backend N G (OwfCommit.V19PublicModel.Protocol I f))
    {H : HonestClocks}
    (honest : HonestAccounting front.toReduction (OwfCommit.V19PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion front.toReduction U B.execution H
      (OwfCommit.V19PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock front.toReduction backend.clock).time :=
  V19NativeCHVCompiler.argument front.toReduction hf S U L.compile N backend honest

end
end OwfCommit.NativeDirectedArgument
