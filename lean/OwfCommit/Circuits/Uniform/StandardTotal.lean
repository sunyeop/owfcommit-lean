import OwfCommit.Circuits.Uniform.StandardCandidate
import OwfCommit.Circuits.Embedding.BasisTotal

/-!
# Hardness for inverters that always return a candidate

A fresh flag set by one X gate embeds a total inverter in the flagged model.
Conversely, dropping the flag from a normalized circuit preserves every
successful inversion and may add more. The two reductions establish
equivalence of hardness even though a total inverter cannot return failure.
-/
namespace OwfCommit.CircuitStandard

open CircuitBasis (totalFamily total_distribution totalRead totalRead_some total_cost)
open FairTapeMachine (original)
open UniformInverter (backend)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {d : ℕ → ℕ} {f : FunctionFamily d}

namespace Circuit

variable (A : Circuit d)

def flagged : Circuit d := circuit (totalFamily (board A))

theorem flagged_cost (n : ℕ) :
    (A.flagged.word n).length = (A.word n).length+1 ∧ A.flagged.wires n = 1+A.wires n :=
  (total_cost (board A)).2.2.2.2 n

theorem flagged_run (fit : ∀ n, n+1 ≤ A.data n) :
    A.flagged.run = fun n y => (A.answers fit n y).map some := by
  funext n y
  rw [run_eq]
  have h : (A.flagged.measure n y).map (A.flagged.readout.read n (A.flagged.data n)) =
      (A.measure n y).map (totalRead n (A.data n)) :=
    total_distribution (board A) n (image (d := d) A.reserve n y)
  rw [h,answers,PMF.map_comp]
  exact congrArg (fun g => (A.measure n y).map g) (funext fun j => totalRead_some (fit n) j)

end Circuit

theorem OneWay.hard (h : OneWay f) : Hard f := by
  intro A fit
  rw [A.success_eq f fit,← A.flagged_run fit]
  exact h A.flagged

/--
The negligible-success requirement is equivalent for total inverters and
inverters with an explicit failure outcome.
-/
theorem hard_iff (f : FunctionFamily d) : Hard f ↔ OneWay f :=
  ⟨Hard.oneWay,OneWay.hard⟩

/--
Given a classical evaluator, total-circuit hardness suffices for machine
one-wayness and follows from it.
-/
theorem total_iff (h : Evaluated f) :
    Hard f ↔ IsPostQuantumOWF (original backend d) f :=
  (hard_iff f).trans ((show OneWay f ↔ OWF f from
    ⟨fun e => ⟨h,e⟩,And.right⟩).trans (exact_iff h))

theorem total_existence_iff :
    (∃ (w : ℕ → ℕ) (g : FunctionFamily w), IsPostQuantumOWF (original backend w) g) ↔
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w), Evaluated g ∧ Hard g := by
  rw [existence_iff]
  exact exists_congr fun _ => exists_congr fun g => and_congr_right fun _ => (hard_iff g).symm

end
end OwfCommit.CircuitStandard
