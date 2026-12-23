import V19NativeCHVCompiler
import V19UniformPublicStop
import HonestArgumentCost
import NativeDirectedArgument
import V19NativePreparedCommitment

/-! Manuscript-facing argument with the actual stopping scanner and
honest graph/tape bounds. Only the index length, in addition to the
public hash bounds, is needed to account for the receiver tape. -/
namespace OwfCommit.V19Realization

open V19PublicKey NativeSenderOpening ProverInstruments
open ArgumentReduction ArgumentTheorem VerifiedSimulation
noncomputable section
open private OwfCommit.V19HonestTapeCost.Poly.add from V19HonestTapeCost

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {f : FunctionFamily d} {I : Index F}
  {M : ComputationModel d} {B : SenderSemantics}

theorem wirePolynomial (index : HonestArgumentCost.Polynomial I.length)
    (hash : HonestArgumentCost.Polynomial F.input) :
    HonestArgumentCost.Polynomial I.wire.width :=
  OwfCommit.V19HonestTapeCost.Poly.add index hash

/-- The argument uses the executable public scan at every verification
and the clocks obtained from its witness reduction and primitive costs. -/
theorem argument {K R} (D : WitnessPreservingReduction K R) (hf : IsPostQuantumOWF M f)
    (S : V19NativeCHVCompiler.Backend I f M B) (index : HonestArgumentCost.Polynomial I.length)
    (localCost : HonestArgumentCost.LocalCosts (V19UniformPublicStop.protocol I.wire f))
    (U : ProverInstruments.Family R)
    (C : CircuitSoundness.Compilation D U B.execution (V19UniformPublicStop.protocol I.wire f))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (sim : GuessCircuitCost.Backend N G (V19UniformPublicStop.protocol I.wire f)) :
    CertifiedArgument.Conclusion D U B.execution (HonestArgumentCost.clocks D localCost)
      (V19UniformPublicStop.protocol I.wire f) N sim.faithfulDilation
      (SourceSimulator.registerClock D sim.clock).time := by
  have result (P : BitProtocol) (eq : P = V19PublicTheorem.protocol I.wire f)
      (cost : HonestArgumentCost.LocalCosts P)
      (sound : CircuitSoundness.Compilation D U B.execution P)
      (simulator : GuessCircuitCost.Backend N G P) :
      CertifiedArgument.Conclusion D U B.execution (HonestArgumentCost.clocks D cost) P N
        simulator.faithfulDilation (SourceSimulator.registerClock D simulator.clock).time := by
    subst P
    exact V19NativeCHVCompiler.argument D hf S U sound N simulator
      (HonestArgumentCost.v19 I.wire f D cost S.width hf.outputLength (wirePolynomial index S.width))
  exact result _ (V19UniformPublicStop.protocol_eq I.wire f) localCost C sim

/-- Concrete instance whose public input is a binary directed adjacency
matrix and whose witness is an encoded cyclic ordering. -/
theorem directedArgument (hf : IsPostQuantumOWF M f)
    (S : V19NativeCHVCompiler.Backend I f M B) (index : HonestArgumentCost.Polynomial I.length)
    (localCost : HonestArgumentCost.LocalCosts (V19UniformPublicStop.protocol I.wire f))
    (U : ProverInstruments.Family DirectedHamiltonian.relation)
    (C : CircuitSoundness.Compilation DirectedHamiltonian.reduction U B.execution
      (V19UniformPublicStop.protocol I.wire f))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (sim : GuessCircuitCost.Backend N G (V19UniformPublicStop.protocol I.wire f)) :
    CertifiedArgument.Conclusion DirectedHamiltonian.reduction U B.execution
      (HonestArgumentCost.clocks DirectedHamiltonian.reduction localCost)
      (V19UniformPublicStop.protocol I.wire f) N sim.faithfulDilation
      (SourceSimulator.registerClock DirectedHamiltonian.reduction sim.clock).time :=
  argument DirectedHamiltonian.reduction hf S index localCost U C N sim

open V19NativePreparedCommitment (semantics InterpreterRun InterpreterTarget)
open V19NativeCHVCompiler (Reflection)
open private OwfCommit.V19PublicModel.Protocol from V19PublicModel

/-- End-to-end statement for a binary witness compiler. The native
collision program, public scanner, honest schedules and response sectors
are determined by the data in this statement. -/
theorem preparedArgument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (hf : IsPostQuantumOWF M f) {J : Interpreter} {efficient : BitProtocol → Prop}
    (estimates : V19FiniteGateCompiler.Estimates)
    (efficientRun : efficient (V19PublicTheorem.protocol I.wire f))
    (width : HonestArgumentCost.Polynomial F.input) (index : HonestArgumentCost.Polynomial I.length)
    (constant : ℕ+) (reflection : ∀ p : J.Program, Reflection (I := I) (f := f) J p)
    (target : InterpreterTarget (I := I) (f := f) (M := M) J reflection constant)
    (compile : ∀ (p : J.Program) (sign : Bool) (k a : ℕ),
      InterpreterRun (I := I) (f := f) (M := M) J p sign k a constant (reflection p))
    (localCost : HonestArgumentCost.LocalCosts (V19PublicTheorem.protocol I.wire f))
    (U : ProverInstruments.Family R)
    (sound : NativeResponseSectors.AttackImplementation front.toReduction U
      (semantics (I := I) (f := f) J efficient).execution (V19PublicTheorem.protocol I.wire f))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (sim : GuessCircuitCost.Backend N G (V19PublicTheorem.protocol I.wire f)) :
    CertifiedArgument.Conclusion front.toReduction U (semantics (I := I) (f := f) J efficient).execution
      (HonestArgumentCost.clocks front.toReduction localCost) (V19PublicTheorem.protocol I.wire f)
      N sim.faithfulDilation (SourceSimulator.registerClock front.toReduction sim.clock).time := by
  obtain ⟨fast,correct,hide,bind⟩ := V19NativePreparedCommitment.commitment hf estimates
    efficientRun width constant reflection target compile
  exact CertifiedArgument.argument_of_commitment front.toReduction _ U sound.compile N sim
    (HonestArgumentCost.v19 I.wire f front.toReduction localCost width hf.outputLength
      (wirePolynomial index width)) (SourceSimulator.registerClock front.toReduction sim.clock)
    fast correct hide bind

end
end OwfCommit.V19Realization
