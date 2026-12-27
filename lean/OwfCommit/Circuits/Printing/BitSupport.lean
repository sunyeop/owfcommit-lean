import OwfCommit.Circuits.Printing.BitPrint

/-!
# The class of all retained opening laws and scores

A polynomial bound on the protocol round count suffices for one
original finite controller to serve every stopping rule and size.
In the other direction printing the two lists does not use the bound.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open NativeSenderOpening ProverInstruments ClassicalInteraction
open AdaptiveSender (build)
open CircuitFreshSender (initial)
open CircuitModel (machine Network Interface)
open FrontierCircuit (Device)
open CircuitModel.BitPrefix (law)
open SenderMachine (Query)
open NPRowCodec (encodeNat)
open HonestImplementationTiming (Efficient)
open SharedOpeningProgram (Hardware)
open WordAlgorithmGrowth (Poly)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
set_option maxRecDepth 3400

namespace FixedBit

variable (P : BitProtocol)

theorem class_iff (p : Poly id P.rounds) (T : ℕ → Circuit) :
    (∃ M : Hardware, SameOpening P (SenderMachine.interpreter.circuit P M) T) ↔
      ∃ A : FixedBit, SameOpening P A.game T := by
  constructor
  · rintro ⟨M,e⟩
    obtain ⟨A,_,_,h⟩ := raise M
    exact ⟨A,(h P).symm.trans e⟩
  · rintro ⟨A,e⟩
    obtain ⟨M,h⟩ := A.lower P p
    exact ⟨M,h.symm.trans e⟩

theorem gap_eq {M : Hardware} {A : FixedBit}
    (h : SameOpening P (SenderMachine.interpreter.circuit P M) A.game) (n : ℕ) :
    (FixedExecution.execution.openingTest P M n).signedGap P n =
      (execution.openingTest P A n).signedGap P n := h.gap n (fun _ => true)

theorem binding_iff (p : Poly id P.rounds) :
    CollapseBinding FixedExecution.execution P ↔ CollapseBinding execution P := by
  constructor
  · intro h A
    change FixedBit at A
    obtain ⟨M,g⟩ := A.lower P p
    simp only [← gap_eq P g.symm]
    exact h M
  · intro h M
    change Hardware at M
    obtain ⟨A,_,_,g⟩ := raise M
    simp only [gap_eq P (g P)]
    exact h A

end FixedBit
end
end OwfCommit.PrintedCircuit.Static.Window
