import OwfCommit.Circuits.Printing.Verifier

/-!
# Exact simulation of guarded verifier calls

A query is active when its encoding fits the public size limit and its
private dimension is a power of two. Otherwise both descriptions use the idle
action on the given dimension. The implementation is chosen before the query,
continuation and reference system.
-/
namespace OwfCommit.PrintedCircuit.Static.Verifier

open ClassicalInteraction ProverInstruments
open AdaptiveVerifier (Active Input input dimension transport_equiv)
open AdaptiveVerifierQuery (Query)
open CircuitContinuation (Equivalent follow idle)
open CircuitModel (machine)
open SharedOpeningProgram (Hardware)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
set_option maxRecDepth 3200

/--
Run the finite verifier on the original query if the guard accepts. On
rejection, return the idle action in the same dimension.
-/
def clocked (M : Hardware) (c k : ℕ) (q : Query) : Action Message q.round.d :=
  if Active c k q then (machine M).act q.round.size q.round.d q.encode
  else idle q.round.d

/--
Agreement on every query and joint input after every continuation that
maps zero to zero separately for each reported outcome.
-/
def Implements (V : Verifier) (M : Hardware) :=
  ∀ q : Query, Equivalent (V.act q) (clocked M V.coefficient V.degree q)

theorem from_format (M : Hardware) (c k : ℕ) (f : Form)
    (proof : ∀ T : Dialogue.Law (AdaptiveVerifier.width (c := c) (k := k)),
      Dialogue.Stack AdaptiveVerifier.size input T →
        Dialogue.Fixed AdaptiveVerifier.size f.word T) :
    ∃ V : Verifier, V.coefficient = c ∧ V.degree = k ∧ V.form = f ∧ V.Implements M := by
  let T : Dialogue.Law (AdaptiveVerifier.width (c := c) (k := k)) :=
    fun x _ => follow ((machine M).act (AdaptiveVerifier.size x)
      (2^AdaptiveVerifier.width x) (input x))
  have H : Dialogue.Stack AdaptiveVerifier.size input T :=
    ⟨M,fun _ _ _ _ _ => rfl⟩
  obtain ⟨F,le,out,h,R,d⟩ := proof T H
  let V : Verifier := ⟨c,k,f,F,h,le,out,R⟩
  refine ⟨V,rfl,rfl,rfl,?_⟩
  intro q
  rw [act_eq]
  by_cases ok : Active c k q
  · let x : V.Domain := ⟨q,ok⟩
    obtain ⟨A,E,P⟩ := V.agrees.legal x
    rw [show V.adaptive.act q = _ from E,clocked,ite_eq_left (show Active V.coefficient V.degree q from ok)]
    apply transport_equiv
    intro t K z ρ
    exact (P K ρ).symm.trans (d x t K z ρ)
  · rw [V.agrees.other q ok,clocked,ite_eq_right (show ¬ Active V.coefficient V.degree q from ok)]
    exact fun _ _ _ => rfl

/--
Compile a finite verifier into a circuit indexed by framed request length.
The circuit implements the specified guard on every query.
-/
theorem framed_of_program (M : Hardware) (c k : ℕ) :
    ∃ V : Verifier, V.coefficient = c ∧ V.degree = k ∧ V.form = .framed ∧ V.Implements M :=
  from_format M c k .framed (fun T => (Dialogue.verifier_query_iff c k T).mp)

/--
Pad requests so that the public clock determines the gate list before the
verifier learns the query contents.
-/
theorem padded_of_program (M : Hardware) (c k : ℕ) :
    ∃ V : Verifier, V.coefficient = c ∧ V.degree = k ∧ V.form = .padded ∧ V.Implements M :=
  from_format M c k .padded (fun T => (Form.by_size c k T).mp)

/--
The finite hardware extracted from a circuit verifier implements the same
guarded actions.
-/
theorem to_program (V : Verifier) : V.Implements V.adaptive.hardware := by
  intro q
  rw [act_eq,clocked]
  by_cases ok : Active V.coefficient V.degree q
  · let x : V.Domain := ⟨q,ok⟩
    rw [ite_eq_left ok]
    have a := V.adaptive.active x
    rw [show V.adaptive.act q = _ from a]
    apply transport_equiv
    exact FreshAncilla.deferred _ _ _ _ _ _
      (V.adaptive.installed.stack.load x) (V.adaptive.installed.stack.read x)
  · rw [ite_eq_right ok,V.agrees.other q ok]
    exact fun _ _ _ => rfl

end
end OwfCommit.PrintedCircuit.Static.Verifier
