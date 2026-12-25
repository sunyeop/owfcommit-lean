import V19SendProofInitial
import V19ResponderProofMass

/-! The native initial state satisfies the responder's entrance law
with identity embedding on the live sender register. -/
namespace OwfCommit.V19SendProofStart

open ClassicalInteraction
open V19ResponderProofMass (Starts)
open V19UniformSender (Program interpreter width)
open V19SendProofPlan (initial)

theorem starts (P : BitProtocol) (A : Program) (n k : ℕ) :
    Starts (p := width A n) (fun E F => E = F) (interpreter.circuit P A n).initial
      (initial A n k) 1 := by
  intro E F h
  subst E
  exact (V19SendProofInitial.law P A n k F).symm

end OwfCommit.V19SendProofStart
