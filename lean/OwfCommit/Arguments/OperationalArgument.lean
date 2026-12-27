import OwfCommit.Arguments.ArgumentTheorem
import OwfCommit.Arguments.Soundness.NativeWireSoundness
import OwfCommit.Arguments.Graph.ProverInstruments
import OwfCommit.Arguments.RelationEncoding
import OwfCommit.Quantum.RepeatedChannels

/-!
# Security of the argument on encoded messages

Perfect correctness gives acceptance for every honest tape and challenge sequence on a valid
input pair. Given the soundness reduction, verifier simulation and cost bounds, the
commitment theorem yields a statistical zero-knowledge argument for the original relation.
-/
namespace OwfCommit.OperationalArgument

open ArgumentReduction ArgumentTheorem HamiltonianProtocol RelationExecution SequentialSoundness
open VerifierSimulation
noncomputable section

/-- The public verifier reads the wire encodings of the actual honest
    responses produced with the witness returned by the reduction. -/
def WireComplete {K R} (D : WitnessPreservingReduction K R) (P : BitProtocol) : Prop :=
  ∀ (n : ℕ) (x w : Message), R x w →
    ∀ (tapes : Fin (logSquaredRounds n) → RoundTapes P n (D.target n x).vertices)
      (challenges : Fin (logSquaredRounds n) → Bool),
      WireSoundness.checkEncodedRun P n (D.target n x).graph (D.repeatedRun P n x w tapes challenges) = true

theorem complete_on_wire {K R} (D : WitnessPreservingReduction K R) (P : BitProtocol)
    (correct : PerfectlyCorrect P) : WireComplete D P := by
  intro n x w hx tapes challenges
  rw [WireSoundness.checkEncodedRun_eq]
  exact D.repeated_perfectCompleteness P correct n hx tapes challenges

/-- Conditional form of the argument theorem for the measured prover
    and the two sequences of private verifier channels. The interfaces
    identify the actual uniform programs with their finite experiments. -/
theorem argument_of_native_execution {K R} {D : WitnessPreservingReduction K R}
    {B : SenderSemantics} {V : ViewModel} {W : RelationViewModel} {P : BitProtocol}
    {d : ℕ → ℕ} {M : ComputationModel d} {f : FunctionFamily d} {F : NativeTargetHash.Family}
    {H : HonestClocks} (hf : IsPostQuantumOWF M f) (C : NativeConstruction M B f P F)
    (provers : ProverInstruments.Family R)
    (soundness : NativeWireSoundness.Dilation D provers.machines B.execution P)
    (simulation : RepeatedChannels.Simulation V P) (translation : RelationEncoding.Compilation D P W V)
    (accounting : HonestAccounting D P H) :
    B.execution.uniformClassicalP P ∧ H.Polynomial P ∧ WireComplete D P ∧
      ArgumentSecurity D (provers.machines.falseRuns WireSoundness.verifier) W P := by
  obtain ⟨eff, correct, hide, bind⟩ := C.security hf
  refine ⟨eff, accounting.polynomial, complete_on_wire D P correct, ?_⟩
  exact {
    complete := fun n _ _ hx => D.repeated_perfectCompleteness P correct n hx
    sound := soundness.sound bind
    zeroKnowledge := translation.toVerifierCompilation.secure (simulation.toSimulation.toRealization.secure hide) }

end
end OwfCommit.OperationalArgument
