import OwfCommit.Circuits.Ancillas.Simple
import OwfCommit.Circuits.Ancillas.SwapDefs

/-!
# Adding a persistent bank to a circuit with fresh work qubits

The extended circuit keeps the original work width and classical report.
The new persistent wires sit between the private and temporary registers.
-/
namespace OwfCommit.FreshAncilla.Simple
noncomputable section

def logged {q : ℕ} (A : Simple q) (b : ℕ) (le : A.work ≤ b) (mask : Bits b) :
    Simple (q+b) :=
  ⟨A.work,loggedWord q A.work b le A.gates mask,A.answer⟩

end
end OwfCommit.FreshAncilla.Simple
