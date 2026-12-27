import OwfCommit.Circuits.Ancillas.Back
import OwfCommit.Circuits.Ancillas.Install

/-!
# Equivalence on polynomially bounded verifier requests

Each translation chooses one implementation for all sizes. A guarded device
can be matched on every request. An arbitrary device can be matched on all
requests within the prescribed polynomial bound, for every private dimension.
-/
namespace OwfCommit.FreshAncilla

open ProverInstruments (Action)
open AdaptiveVerifierQuery (Query)
open CircuitModel (NandVerifier Interface machine)
open FrontierCircuit (Device)
open AdaptiveVerifier (Active limit active_iff agree_act inactive_load)
open CircuitContinuation (Equivalent Matches disabled)
open SharedOpeningProgram (Hardware)

noncomputable section
set_option maxHeartbeats 610000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2700

def restrict (D : Device) (c k : ℕ) : NandVerifier := ⟨D.network,c,k⟩

theorem restrict_eq (D : Device) (c k : ℕ) (q : Query)
    (fit : q.encode.length ≤ limit c k q.round.size) :
    (restrict D c k).denote.act q.round.size q.round.d q.encode =
      D.denote.act q.round.size q.round.d q.encode := by
  have small : ¬ (restrict D c k).limit q.round.size < q.encode.length := Nat.not_lt.mpr fit
  rw [← D.network_eq]
  simp only [Interface.act,Interface.select,NandVerifier.denote,ite_eq_right small]
  rfl

theorem hardware_eq (D : Device) (c k : ℕ) (q : Query)
    (fit : q.encode.length ≤ limit c k q.round.size) :
    (machine (restrict D c k).toHardware).act q.round.size q.round.d q.encode =
      D.denote.act q.round.size q.round.d q.encode :=
  (agree_act (restrict D c k).correct q).symm.trans (restrict_eq D c k q fit)

def ofGuarded (N : NandVerifier) : Family :=
  Back.family N.toHardware N.coefficient N.degree

theorem ofGuarded_matches (N : NandVerifier) : Matches (ofGuarded N).verifier N.denote := by
  intro q
  by_cases h : Active N.coefficient N.degree q
  · rw [agree_act N.correct q]
    exact Back.correct N.toHardware ⟨q,h⟩
  · have off : ¬ Active (ofGuarded N).coefficient (ofGuarded N).degree q := h
    simp only [Family.verifier,Family.act,dite_eq_right off]
    exact disabled _ _ _ _ (inactive_load N q h)

def ofDevice (D : Device) (c k : ℕ) : Family := ofGuarded (restrict D c k)

/--
On a request within the size limit, the extracted adaptive verifier agrees
with the given device under every allowed continuation.
-/
theorem backward (D : Device) (c k : ℕ) (q : Query)
    (fit : q.encode.length ≤ limit c k q.round.size) :
    Equivalent ((ofDevice D c k).act q)
      (D.denote.act q.round.size q.round.d q.encode) := by
  rw [← restrict_eq D c k q fit]
  exact ofGuarded_matches (restrict D c k) q

def ImplementsOn (c k : ℕ) (T S : ∀ q : Query, Action Message q.round.d) : Prop :=
  ∀ q, q.encode.length ≤ limit c k q.round.size → Equivalent (T q) (S q)

/--
For each fixed polynomial size limit and target action, a verifier with
temporary work qubits realizes that action on the bounded requests if and
only if a uniformly generated device does.
-/
theorem correspondence (c k : ℕ) (T : ∀ q : Query, Action Message q.round.d) :
    (∃ A : Family, ImplementsOn c k T A.act) ↔
    (∃ D : Device, ImplementsOn c k T
      (fun q => D.denote.act q.round.size q.round.d q.encode)) := by
  constructor
  · rintro ⟨A,H⟩
    exact ⟨A.target,fun q fit => Equivalent.trans (H q fit) (A.target_matches q)⟩
  · rintro ⟨D,H⟩
    exact ⟨ofDevice D c k,fun q fit =>
      Equivalent.trans (H q fit) (Equivalent.symm (backward D c k q fit))⟩

end
end OwfCommit.FreshAncilla
