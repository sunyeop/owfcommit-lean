import OwfCommit.Circuits.Inverters.FlagOrdinary
import OwfCommit.Theorems

/-!
# Equivalent one-wayness assumptions for a fixed function family

The machine and circuit formulations use the same `f` and output length `d`.
Both require exact classical evaluation on every input. The inverter may
return any preimage of its challenge, and its success probability is averaged
over a uniform input to `f`.
-/
namespace OwfCommit.CircuitConsequences

open CanonicalCircuit (OWF Evaluated)
open UniformInverter (backend inputWord)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open FairTapeMachine (Code)
open ProtocolConstructionEndpoint (protocol)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000

variable {d : ℕ → ℕ} {f : FunctionFamily d}

/--
Deterministic polynomial-time evaluation by a `TM0` machine is equivalent
to exact evaluation by a finite stack program on the encoded input.
-/
theorem evaluation_iff_machine (f : FunctionFamily d) :
    Evaluated f ↔ ∃ M : Machine, ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)) :=
  (FrontierCircuit.evaluated_iff f).trans
    ((CircuitStandard.evaluated_iff f).trans (CircuitInverter.evaluated_iff f))

/--
Translate the complete one-wayness assumption in both directions.
Evaluation is exact, and every clocked inverter for the specified output
length must have negligible success.
-/
theorem owf_iff_machine (f : FunctionFamily d) :
    OWF f ↔ ∃ M : Machine,
      (∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x))) ∧
      ∀ A : Code backend d, Negligible (inversionProbability f A.run) := by
  constructor
  · intro h
    obtain ⟨M,e⟩ := (evaluation_iff_machine f).mp h.1
    exact ⟨M,e,h.secure.oneWay⟩
  · rintro ⟨M,e,h⟩
    have eval := (evaluation_iff_machine f).mpr ⟨M,e⟩
    exact ⟨eval,(CanonicalCircuit.exact_iff eval).mpr (Theorems.owf_of_total_evaluator M e h)⟩

/--
One-wayness is equivalent to exact evaluation and hardness for arbitrary
polynomial-time circuit printers. A malformed output or an unset success
bit means failure. No validity certificate is required of the printer.
-/
theorem owf_iff_flagged_printers (f : FunctionFamily d) :
    OWF f ↔ Evaluated f ∧ FlaggedInverter.Printed.Hard f := by
  constructor
  · intro h
    exact ⟨h.1,(FlaggedInverter.Printed.exact_iff h.1).mpr h.secure⟩
  · rintro ⟨e,h⟩
    exact ⟨e,(CanonicalCircuit.exact_iff e).mpr
      ((FlaggedInverter.Printed.exact_iff e).mp h)⟩

/--
Apply the machine theorem to the protocol constructed from this circuit
assumption. Its string guarantee here uses a generated public length. The
argument guarantee includes the verifier's retained state and reference
system.
-/
theorem machine_security_of_circuit_owf (h : OWF f) :
    let P := protocol h.secure
    let execution := FixedExecution.execution
    execution.uniformClassicalP P ∧ PerfectlyCorrect P ∧
      StatisticallyHiding execution P ∧ CollapseBinding execution P ∧
      (∀ m, StringCommitment.Generated m →
        StringCommitment.Efficient P m ∧ StringCommitment.Correct P m ∧
        StringHiding.Hiding P m ∧ StringCommitment.Binding P m) ∧
      ∀ R, MachineNP.IsNP R → RetainedView.Argument h.secure R := by
  obtain ⟨M,e,secure⟩ := (owf_iff_machine f).mp h
  exact Theorems.commitments_and_zk M e secure

end OwfCommit.CircuitConsequences
