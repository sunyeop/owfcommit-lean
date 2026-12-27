import OwfCommit.Circuits.Ancillas.Verifier
import OwfCommit.Circuits.Ancillas.Generator
import OwfCommit.Circuits.Ancillas.Continuation

/-!
# The same compiled device on all requests and all auxiliary states

Work is allocated inside the packet. After the call only the old private
prefix is exposed to the next interaction. A wide or unsupported input
is screened by the same bounded guard used by the source.
-/
namespace OwfCommit.FreshAncilla.Family

open AdaptiveVerifier (size input dimension small Active fits transport_equiv
  device device_act inactive_load)
open CircuitContinuation (Equivalent Matches disabled)
open CircuitModel (Network NandVerifier)
open FrontierCircuit (Device)
open SharedOpeningProgram (Hardware)
open AdaptiveVerifierQuery (Query)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable (A : Family)

def hardware : Hardware := (compile_uniform A.ready.1 (fits _ _) A.ready.2).choose

theorem installed : Compiled size input A.program A.output A.hardware :=
  (compile_uniform A.ready.1 (fits _ _) A.ready.2).choose_spec

def guarded : NandVerifier := ⟨Network.ofHardware A.hardware,A.coefficient,A.degree⟩

def target : Device := device A.guarded

theorem valid_call (x : A.Domain) :
    Equivalent (A.act x.val) (A.guarded.denote.act (size x) x.val.round.d (input x)) := by
  rw [active]
  apply transport_equiv
  apply deferred (A.program x) (A.valid x) _ _ _ (A.output x)
  · have len : ¬ A.guarded.limit (size x) < (input x).length := Nat.not_lt.mpr (small x)
    simp only [NandVerifier.denote,ite_eq_right len]
    exact A.installed.network.load x
  · exact A.installed.network.read x

theorem target_matches : Matches A.verifier A.target.denote := by
  intro q
  rw [target,device_act]
  by_cases h : Active A.coefficient A.degree q
  · exact A.valid_call ⟨q,h⟩
  · simp only [verifier,act,dite_eq_right h]
    exact disabled _ _ _ _ (inactive_load A.guarded q h)

theorem compile : ∃ D : Device, Matches A.verifier D.denote :=
  ⟨A.target,A.target_matches⟩

end
end OwfCommit.FreshAncilla.Family
