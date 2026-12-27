import OwfCommit.Circuits.Frontier.Input
import OwfCommit.Circuits.GateProgramSecurity

/-!
# Uniform circuit one-wayness with Mathlib machines and Frontier measurement

Explicit translations relate the classical evaluators and the unary circuit
printers. For every parameter and image, the two quantum implementations have
identical answer distributions. Here every inverter returns an `n`-bit
candidate.
-/
namespace OwfCommit.FrontierCircuit

open UniformInverter (backend)
open GateProgramSecurity (Result)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {d : ℕ → ℕ} {f : FunctionFamily d}

/--
The two circuit descriptions realize precisely the same distributions of
candidates for each input image and security parameter.
-/
theorem law_iff (p : ∀ n, Bits (d n) → PMF (Bits n)) :
    (∃ A : Family d, A.answers = p) ↔
    ∃ (B : CircuitStandard.Circuit d) (h : ∀ n, n+1 ≤ B.data n), B.answers h = p := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨A.toStandard,A.range,funext fun n => funext fun y => (A.answers_eq n y).symm⟩
  · rintro ⟨B,h,rfl⟩
    exact ⟨Family.ofStandard B h,funext fun n => funext fun y => Family.ofStandard_answers B h n y⟩

theorem hard_iff (f : FunctionFamily d) : Hard f ↔ CircuitStandard.Hard f := by
  constructor
  · intro h B enough
    obtain ⟨A,eq⟩ := (law_iff (B.answers enough)).mpr ⟨B,enough,rfl⟩
    have t : A.success f = B.success f enough := by
      funext n
      simp only [Family.success,CircuitStandard.Circuit.success,eq]
    rw [← t]
    exact h A
  · intro h A
    obtain ⟨B,enough,eq⟩ := (law_iff A.answers).mp ⟨A,rfl⟩
    have t : B.success f enough = A.success f := by
      funext n
      simp only [Family.success,CircuitStandard.Circuit.success,eq]
    rw [← t]
    exact h B enough

theorem owf_iff (f : FunctionFamily d) : OWF f ↔ CircuitStandard.OWF f :=
  and_congr (evaluated_iff f) ((hard_iff f).trans (CircuitStandard.hard_iff f))

/--
With exact evaluation of `f`, hardness against these total circuits is
equivalent to machine one-wayness for the same family.
-/
theorem exact_iff (h : Evaluated f) :
    Hard f ↔ IsPostQuantumOWF (FairTapeMachine.original backend d) f :=
  (hard_iff f).trans (CircuitStandard.total_iff ((evaluated_iff f).mp h))

theorem OWF.secure (h : OWF f) : IsPostQuantumOWF (FairTapeMachine.original backend d) f :=
  (exact_iff h.1).mp h.2

theorem existence_iff :
    (∃ (w : ℕ → ℕ) (g : FunctionFamily w),
      IsPostQuantumOWF (FairTapeMachine.original backend w) g) ↔
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w), OWF g := by
  rw [CircuitStandard.existence_iff]
  exact exists_congr fun _ => exists_congr fun g => (owf_iff g).symm

/--
Apply commitment and argument security with a `TM0` evaluator and unary
`TM0` printers for circuits using Frontier measurement.
-/
theorem security_from_frontier_circuits (h : OWF f) : Result h.secure :=
  GateProgramSecurity.standard ((owf_iff f).mp h)

end OwfCommit.FrontierCircuit
