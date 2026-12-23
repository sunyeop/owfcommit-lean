import V19OperationalVerifier
import V19OperationalVerifierGenerator

namespace OwfCommit.V19OperationalVerifier

open GuessCircuitCost
open V19OperationalVerifierChannel

/-- A finite native verifier word induces its own physical simulator generator.
For other private dimensions it uses the one-Hadamard fallback. -/
def generated : V19MeasuredSimulator.Generated native where
  compiler A := V19OperationalVerifierGenerator.compiler A.memory A.physical.block
  program A J := physical A J.d
  emitted A J := by
    rw [V19OperationalVerifierGenerator.emitted]
    by_cases same : J.d = A.memory
    · generalize J.d = d at *
      subst d
      have selected : physical A A.memory = A.physical := dite_eq_left rfl
      simp only [ite_true,selected]
    · have fallback : physical A J.d = V19VerifierScopeWitness.physical J.d := dite_eq_right same
      simp only [ite_eq_right same,fallback]
  valid A J := preserves A J.d

/-- Both the measured condition and the emitted block follow from the supplied
typed verifier gates and their syntactic checks. -/
noncomputable def registration : V19MeasuredSimulator.Registration native protocol :=
  generated.exact (fun A J i j => measured A J (Matrix.single i j 1))

end OwfCommit.V19OperationalVerifier
