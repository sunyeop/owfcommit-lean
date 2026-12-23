import BindingModelAdequacy
import V19PublicHiding

/-! The actual stopped v19 protocol under an unrestricted opening-test
interpretation. The receiver remains the operational quantum receiver. -/
namespace OwfCommit.V19BindingSemantics

open BindingModelAdequacy

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (K : V19Grid.KeyWire F) (f : FunctionFamily d)

theorem not_collapseBinding :
    ¬ CollapseBinding allTests.execution (V19PublicTheorem.protocol K f) :=
  BindingModelAdequacy.not_collapseBinding
    (eventually_opposite (V19PublicTheorem.perfectlyCorrect K f)
      (V19PublicHiding.statisticallyHiding allTests K f)).frequently

/-- A security certificate for the unrestricted interpretation would imply
collapse binding of the actual stopped protocol under the OWF assumption. -/
theorem not_security {M : ComputationModel d} (hf : IsPostQuantumOWF M f) :
    ¬ Nonempty (V19PublicTheorem.Security M allTests f K) := by
  rintro ⟨certificate⟩
  exact not_collapseBinding K f (V19PublicTheorem.commitment hf certificate).2.2.2

end OwfCommit.V19BindingSemantics
