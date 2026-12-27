import OwfCommit.Arguments.Verifiers.OperationalVerifier
import OwfCommit.Arguments.Verifiers.OperationalVerifierGenerator

/-!
# Exact simulation of the verifier's matched branch

The generator emits the verifier's physical block at its declared private dimension and a
fallback block at other dimensions. In either case the matched operation agrees with the
verifier instrument on every matrix unit.
-/
namespace OwfCommit.OperationalVerifier

open GuessCircuitCost
open OperationalVerifierChannel

/-- A finite native verifier word induces its own physical simulator generator.
For other private dimensions it uses the one-Hadamard fallback. -/
def generated : MeasuredSimulator.Generated native where
  compiler A := OperationalVerifierGenerator.compiler A.memory A.physical.block
  program A J := physical A J.d
  emitted A J := by
    rw [OperationalVerifierGenerator.emitted]
    by_cases same : J.d = A.memory
    · generalize J.d = d at *
      subst d
      have selected : physical A A.memory = A.physical := dite_eq_left rfl
      simp only [ite_true,selected]
    · have fallback : physical A J.d = VerifierScopeWitness.physical J.d := dite_eq_right same
      simp only [ite_eq_right same,fallback]
  valid A J := preserves A J.d

/-- Both the measured condition and the emitted block follow from the supplied
typed verifier gates and their syntactic checks. -/
noncomputable def registration : MeasuredSimulator.Registration native protocol :=
  generated.exact (fun A J i j => measured A J (Matrix.single i j 1))

end OwfCommit.OperationalVerifier
