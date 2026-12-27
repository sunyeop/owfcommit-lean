import OwfCommit.Model.BindingModelAdequacy
import OwfCommit.Commitment.PublicHiding

/-!
The stopped protocol fails collapse-binding if the experiment admits arbitrary opening
tests. This example isolates the role of the uniform sender restriction. The receiver
still uses the operational quantum model.
-/
namespace OwfCommit.BindingSemantics

open BindingModelAdequacy

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

theorem not_collapseBinding :
    ¬ CollapseBinding allTests.execution (PublicTheorem.protocol K f) :=
  BindingModelAdequacy.not_collapseBinding
    (eventually_opposite (PublicTheorem.perfectlyCorrect K f)
      (PublicHiding.statisticallyHiding allTests K f)).frequently

/-- A security certificate for the unrestricted interpretation would imply
collapse binding of the actual stopped protocol under the OWF assumption. -/
theorem not_security {M : ComputationModel d} (hf : IsPostQuantumOWF M f) :
    ¬ Nonempty (PublicTheorem.Security M allTests f K) := by
  rintro ⟨certificate⟩
  exact not_collapseBinding K f (PublicTheorem.commitment hf certificate).2.2.2

end OwfCommit.BindingSemantics
