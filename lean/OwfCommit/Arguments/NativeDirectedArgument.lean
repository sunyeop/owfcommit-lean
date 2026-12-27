import OwfCommit.Arguments.Graph.DirectedHamiltonian
import OwfCommit.Extraction.NativeResponseSectors
import OwfCommit.Extraction.CHV.NativeCHVCompiler

/-!
# Arguments through directed Hamiltonian cycles

Apply the certified argument to directed Hamiltonian cycles. A compiler that maps statements
to directed graphs and witnesses to cycles then gives the argument for the source relation.
-/
namespace OwfCommit.NativeDirectedArgument

open ArgumentReduction ArgumentTheorem VerifiedSimulation
open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : PublicHashKey.Index F}
  {f : FunctionFamily d} {M : ComputationModel d} {B : SenderSemantics}

/-- Instantiate the argument with the binary directed Hamiltonian cycle relation. -/
theorem directed (hf : IsPostQuantumOWF M f) (S : NativeCHVCompiler.Backend I f M B)
    (U : ProverInstruments.Family DirectedHamiltonian.relation)
    (L : NativeResponseSectors.AttackImplementation DirectedHamiltonian.reduction U B.execution
      (OwfCommit.PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (backend : GuessCircuitCost.Backend N G (OwfCommit.PublicModel.Protocol I f))
    {H : HonestClocks}
    (honest : HonestAccounting DirectedHamiltonian.reduction (OwfCommit.PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion DirectedHamiltonian.reduction U B.execution H
      (OwfCommit.PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock DirectedHamiltonian.reduction backend.clock).time :=
  NativeCHVCompiler.argument DirectedHamiltonian.reduction hf S U L.compile N backend honest

/-- A compiler takes a public statement to a directed graph and a witness to a cycle in that
graph. Compose the argument with these two maps for the source relation. -/
theorem argument {R : Relation} (front : DirectedHamiltonian.BinaryCompiler R)
    (hf : IsPostQuantumOWF M f) (S : NativeCHVCompiler.Backend I f M B)
    (U : ProverInstruments.Family R)
    (L : NativeResponseSectors.AttackImplementation front.toReduction U B.execution
      (OwfCommit.PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (backend : GuessCircuitCost.Backend N G (OwfCommit.PublicModel.Protocol I f))
    {H : HonestClocks}
    (honest : HonestAccounting front.toReduction (OwfCommit.PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion front.toReduction U B.execution H
      (OwfCommit.PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock front.toReduction backend.clock).time :=
  NativeCHVCompiler.argument front.toReduction hf S U L.compile N backend honest

end
end OwfCommit.NativeDirectedArgument
