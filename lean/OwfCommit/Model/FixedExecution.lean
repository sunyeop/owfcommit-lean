import OwfCommit.Protocol.ProtocolSecurity
import OwfCommit.Model.FixedExecutionTransport

/-!
# Commitment in a fixed execution model

After the first public failure, every extension of the transcript leads to rejection.
Postponing that rejection allows every protocol to use the same sender interpreter.
-/
namespace OwfCommit.FixedExecution

open ClassicalInteraction NativeSenderOpening
open HonestImplementationTiming (Efficient)
open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (publicIndex)
open ProtocolConstructionEndpoint (protocol honest_efficiency_correctness_hiding)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

/-- Use the same interpreter for every function family and security parameter. The protocol
determines the public replies and verification test. -/
def sender : SenderSemantics :=
  SenderMachine.interpreter.semantics Efficient (fun _ _ _ => true)

/-- Combine the uniform sender and distinguisher with the unrestricted quantum receiver
model. -/
def execution : ExecutionModel := sender.execution

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

/-- A failed public test precludes a valid opening on every continuation. Both measurement
experiments therefore give the same acceptance probabilities with immediate or postponed
rejection. -/
theorem collapse_binding : CollapseBinding execution (protocol hf) :=
  FixedExecutionTransport.postpone SenderMachine.interpreter Efficient
    (StoppedSecurity.padded (publicIndex hf).wire (normalized hf).g)
    (ExchangeGrammar.rule (publicIndex hf).wire (normalized hf).g)
    (UniformPublicStop.live (publicIndex hf).wire (normalized hf).g)
    (UniformPublicStop.stopping (publicIndex hf).wire (normalized hf).g
      (protocol hf)) (ProtocolSecurity.collapse_binding hf)

/-- Collect the efficiency and security guarantees for the constructed protocol under the
fixed execution model. -/
theorem commitment :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) :=
  ⟨(honest_efficiency_correctness_hiding hf).1, (honest_efficiency_correctness_hiding hf).2.1, (honest_efficiency_correctness_hiding hf).2.2 sender, collapse_binding hf⟩

/-- Quantify over function families after fixing the computation and execution models. For
each one-way family, the construction witnesses the required existence claim. -/
theorem commitment_of_one_wayness (length : ℕ → ℕ) :
    MainClaim (FairTapeMachine.original UniformInverter.backend length) execution :=
  fun _ h => ⟨protocol h, commitment h⟩

end

end OwfCommit.FixedExecution
