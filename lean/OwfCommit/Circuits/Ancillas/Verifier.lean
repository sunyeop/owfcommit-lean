import OwfCommit.Circuits.Ancillas.Family
import OwfCommit.Circuits.Ancillas.Action

/-!
# The source verifier with an arbitrary temporary register

An unsupported request uses an idle action. The private prefix is
separate from the program width and the classical history length.
-/
namespace OwfCommit.FreshAncilla.Family

open ProverInstruments (Action)
open AdaptiveVerifier (size input Active active_iff dimension transport Bounded limit)
open CircuitContinuation (Verifier idle)
open AdaptiveVerifierQuery (Query)
open SharedOpening (decodeReport decodeReport_length)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable (A : Family)

def measured (x : A.Domain) :=
  action (A.program x) (A.valid x) (decodeReport ∘ A.output x)

def act (q : Query) : Action Message q.round.d :=
  if h : Active A.coefficient A.degree q then
    transport h.2 (A.measured ⟨q,h⟩)
  else idle q.round.d

theorem active (x : A.Domain) :
    A.act x.val = transport (dimension x) (A.measured x) := by
  rw [act,dite_eq_left x.property]

theorem oversized (q : Query) (bad : limit A.coefficient A.degree q.round.size < q.encode.length) :
    A.act q = idle q.round.d := by
  rw [act,dite_eq_right]
  exact fun h => Nat.not_le_of_gt bad (((active_iff _ _ _).mp h).1)

theorem unsupported (q : Query) (bad : 2^Nat.clog 2 q.round.d ≠ q.round.d) :
    A.act q = idle q.round.d := by
  rw [act,dite_eq_right]
  exact fun h => bad h.2

theorem measured_bound (x : A.Domain) :
    Bounded (A.measured x) (A.cap (size x)) := by
  intro i m c h
  let z := results (A.work x) (A.records x) i
  exact (decodeReport_length (bits := A.output x (bits z.1 z.2)) h).trans (A.out_le x _)

theorem bound (q : Query) :
    Bounded (A.act q) (A.cap q.round.size) := by
  by_cases p : Active A.coefficient A.degree q
  · rw [act,dite_eq_left p]
    exact Bounded.transport p.2 (A.measured_bound ⟨q,p⟩)
  · rw [act,dite_eq_right p]
    intro i m c h
    change none = some (m,c) at h
    contradiction

def verifier : Verifier where
  cap := A.cap
  act := A.act
  bound q i {_ _} h := (Nat.le_add_right _ _).trans (A.bound q i h)

end
end OwfCommit.FreshAncilla.Family
