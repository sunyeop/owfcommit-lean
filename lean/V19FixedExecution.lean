import V19Complete
import V19FixedExecutionTransport

/-! Instantiate MainClaim with a single execution model independent of the one-way function. -/
namespace OwfCommit.V19FixedExecution

open ClassicalInteraction NativeSenderOpening
open V19HonestProofTiming (Efficient)
open V19PadProofNormalize (Secure normalized)
open V19TargetProofEndpoint (publicIndex)
open V19ConstructProofEndpoint (protocol honest)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

/-- One sender interpreter for all choices of the function and all security
parameters. The protocol itself supplies the public replies and verification. -/
def sender : SenderSemantics :=
  V19UniformSender.interpreter.semantics Efficient (fun _ _ _ => true)

def execution : ExecutionModel := sender.execution

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

/-- Public failure is an absorbing rejection irrespective of how long the
sender continues to run. No function-specific stop test is part of the model. -/
theorem binding : CollapseBinding execution (protocol hf) :=
  V19FixedExecutionTransport.postpone V19UniformSender.interpreter Efficient
    (V19StoppedSecurity.padded (publicIndex hf).wire (normalized hf).g)
    (V19Abort.rule (publicIndex hf).wire (normalized hf).g)
    (V19UniformPublicStop.live (publicIndex hf).wire (normalized hf).g)
    (V19UniformPublicStop.stopping (publicIndex hf).wire (normalized hf).g
      (protocol hf)) (V19Complete.binding hf)

theorem commitment :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) :=
  ⟨(honest hf).1, (honest hf).2.1, (honest hf).2.2 sender, binding hf⟩

/-- The original existential specification for the concrete uniform models.
Both models are fixed before the one-way family is quantified. -/
theorem mainClaim (length : ℕ → ℕ) :
    MainClaim (V19FairTapeMachine.original V19UniformInverter.backend length) execution :=
  fun _ h => ⟨protocol h, commitment h⟩

end

end OwfCommit.V19FixedExecution
