import OwfCommit.Opening.SenderCircuit.Initial
import OwfCommit.Recording.ResponseSampler.Mass

/-! The native initial state satisfies the responder's entrance law
with identity embedding on the live sender register. -/
namespace OwfCommit.SenderCircuitStart

open ClassicalInteraction
open ResponseSamplerMass (Starts)
open SenderMachine (Program interpreter width)
open SenderCircuitPlan (initial)

theorem starts (P : BitProtocol) (A : Program) (n k : ℕ) :
    Starts (p := width A n) (fun E F => E = F) (interpreter.circuit P A n).initial
      (initial A n k) 1 := by
  intro E F h
  subst E
  exact (SenderCircuitInitial.law P A n k F).symm

end OwfCommit.SenderCircuitStart
