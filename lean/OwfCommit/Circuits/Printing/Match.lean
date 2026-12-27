import OwfCommit.Circuits.Printing.VerifierIff
import OwfCommit.Circuits.Interactions.ContinuationWatchRound

/-!
# A clocked verifier in the finite-control interaction model

The finite-control side supplies its own measurements, output alphabet
and abort conventions. Equality of continuations allows unused reports
and zero rows. The bounded prefix guard is applied before loading gates.
-/
namespace OwfCommit.PrintedCircuit.Static.Verifier

open ClassicalInteraction ProverInstruments
open AdaptiveVerifier (Active active_iff inactive_load)
open AdaptiveVerifierQuery (Query)
open CircuitContinuation (Equivalent disabled)
open CircuitModel (machine Interface Network NandVerifier)
open SharedOpeningProgram (Hardware)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

def guarded (M : Hardware) (c k : ℕ) : NandVerifier := ⟨Network.ofHardware M,c,k⟩

variable {V : Verifier} {M : Hardware} {c k : ℕ}

theorem active_eq (q : Query) (a : Active c k q) :
    (guarded M c k).denote.act q.round.size q.round.d q.encode =
      (machine M).act q.round.size q.round.d q.encode := by
  have le : ¬ (guarded M c k).limit q.round.size < q.encode.length :=
    Nat.not_lt.mpr ((active_iff _ _ _).mp a).1
  rw [← Network.hardware_eq M]
  simp only [Interface.act,Interface.select,NandVerifier.denote,ite_eq_right le]
  rfl

theorem Implements.matching (H : V.Implements M) :
    CircuitContinuation.Matches V.port (guarded M V.coefficient V.degree).denote := by
  intro q
  have g : Equivalent (V.act q) (clocked M V.coefficient V.degree q) := H q
  rw [clocked] at g
  split at g
  · rename_i ok
    rw [active_eq q ok]
    intro r K z ρ
    exact g K z ρ
  · rename_i bad
    intro r K z ρ
    exact (g K z ρ).trans (disabled _ _ _ _ (inactive_load (guarded M _ _) q bad) K z ρ)

end
end OwfCommit.PrintedCircuit.Static.Verifier
