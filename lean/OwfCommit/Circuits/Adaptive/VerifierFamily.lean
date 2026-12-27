import OwfCommit.Circuits.Adaptive.VerifierSource
import OwfCommit.Circuits.Control.Feedforward
import OwfCommit.Circuits.Interactions.ContinuationVerifier

/-!
# Uniform sources and their compiled verifier

Only one finite TM0 writes all programs and another reads every
measurement history. The capacity of the classical message register is
deduced from the running time and input length of the latter machine.
-/
namespace OwfCommit.AdaptiveVerifier

open AdaptiveVerifierQuery (Query)
open CircuitContinuation (Verifier Matches idle)
open CircuitDefer (Queries)
open CircuitFeedforward (Generated generated_iff)
open FrontierCircuit (Device)
open WordAlgorithmGrowth (Poly)
open SharedOpeningProgram (Hardware)
open SharedOpening (decodeReport_length)
open FiniteGateSet (basis)
open ProverInstruments (Action)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700

def ceiling {X : Type} {r f : X → ℕ} (p : Poly r f) (n : ℕ) :=
  p.choose * (n+1)^p.choose_spec.choose

theorem dominates {X : Type} {r f : X → ℕ} (p : Poly r f) (x : X) :
    f x ≤ ceiling p (r x) :=
  p.choose_spec.choose_spec x

theorem ceiling_poly {X : Type} {r f : X → ℕ} (p : Poly r f) :
    Poly id (ceiling p) :=
  ⟨p.choose,p.choose_spec.choose,fun _ => le_rfl⟩

def Bounded {d : ℕ} (S : Action Message d) (n : ℕ) : Prop :=
  ∀ i {m c : Message}, S.report i = some (m,c) → m.length+c.length ≤ n

theorem Bounded.transport {a b n : ℕ} {S : Action Message a} (e : a = b)
    (h : Bounded S n) : Bounded (transport e S) n := by
  subst b
  exact h

structure Family extends Source where
  generated : Generated size input program output

namespace Family

variable (A : Family)

theorem ready : A.toSource.Ready :=
  (generated_iff (fits _ _)).mp A.generated

def cap := ceiling (A.generated.bound (fits _ _))

theorem cap_poly : Poly id A.cap := ceiling_poly _

theorem out_le (x : A.toSource.Domain) (h : Bits (A.records x)) :
    (A.output x h).length ≤ A.cap (size x) :=
  dominates (A.generated.bound (fits _ _)) ⟨x,h⟩

theorem measured_bound (x : A.toSource.Domain) :
    Bounded (A.measured x) (A.cap (size x)) := by
  intro i m c h
  exact (decodeReport_length (bits := A.output x ((basis _).symm i)) h).trans (A.out_le x _)

theorem bound (q : Query) :
    Bounded (A.act q) (A.cap q.round.size) := by
  by_cases p : Active A.coefficient A.degree q
  · rw [Source.act,dite_eq_left p]
    exact Bounded.transport p.2 (A.measured_bound ⟨q,p⟩)
  · rw [Source.act,dite_eq_right p]
    intro i m c h
    change none = some (m,c) at h
    contradiction

def verifier : Verifier where
  cap := A.cap
  act := A.act
  bound q i {_ _} h := (Nat.le_add_right _ _).trans (A.bound q i h)

theorem oversized (q : Query) (bad : limit A.coefficient A.degree q.round.size < q.encode.length) :
    A.verifier.act q = idle q.round.d := A.toSource.oversized q bad

theorem unsupported (q : Query) (bad : 2^Nat.clog 2 q.round.d ≠ q.round.d) :
    A.verifier.act q = idle q.round.d := A.toSource.unsupported q bad

/-- The chosen hardware only needs to implement the source on supported
queries. The target then installs a guard and compiles that guard as well. -/
def hardware : Hardware := A.ready.install.choose

theorem implemented : A.toSource.Implements A.hardware := A.ready.install.choose_spec.1

def target : Device := device (A.guarded A.hardware)

theorem target_matches : Matches A.verifier A.target.denote :=
  A.ready.install.choose_spec.2

theorem compile : ∃ D : Device, Matches A.verifier D.denote :=
  ⟨A.target,A.target_matches⟩

end Family
end
end OwfCommit.AdaptiveVerifier
