import OwfCommit.Recording.GuessCircuit.Linear
import OwfCommit.Circuits.MeasuredPrograms.Events

/-! Bind a continuation only at reachable outputs. Pull independent finite averages through the prefix. -/
namespace OwfCommit.GuessCircuitDomain

open ClassicalInteraction Matrix FiniteGateSet
open MeasuredProgramPlan (Plan eval Bounded detect)
open SimulationBranchSpec (Realization)
open SimulationBranchColumns (Path index amplitude success success_eq)
open SimulationBranchTree (traces)
open MeasuredProgramPaths (pathValue)
open PhysicalReadout (Dilation)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open GuessCircuitPaths (yes effect)
open GuessCircuitLinear (scale)
open ResponseSamplerLocal (bind bounded_bind_of_output eval_bind)
open MeasuredProgramEvents (eval_sum)

variable {α β : Type} {d k c t q : ℕ} (P : Plan α d k)

theorem agree (n : ℕ) (h : List (Bits k)) (E F : α → Operator d)
    (eq : ∀ a : List (Bits k), a.length = n → E (P.output (h ++ a)) = F (P.output (h ++ a))) :
    eval P n h E = eval P n h F := by
  induction n generalizing h with
  | zero => simpa [eval] using eq [] rfl
  | succ n ih =>
    have next (u : Bits k) : eval P n (h ++ [u]) E = eval P n (h ++ [u]) F := by
      apply ih
      intro a ha
      simpa only [List.append_assoc,List.singleton_append] using eq (u::a) (by simp [ha])
    rw [eval,eval]
    cases P.word h <;> simp only [next]

def Lands (P : Plan α d k) (t : ℕ) (a : α) : Prop :=
  ∃ h : List (Bits k), h.length = t ∧ P.output h = a

theorem bound {Q : α → Plan β d k} (p : Bounded P t)
    (r : ∀ a, Lands P t a → Bounded (Q a) q) : Bounded (bind P t Q) (t+q) :=
  bounded_bind_of_output P t Q p (fun h l => r _ ⟨h,l,rfl⟩)

theorem continueAt {Q : α → Plan Bool d k} {E : α → Operator d}
    (target : ∀ a, Lands P t a → eval (Q a) q [] yes = E a) :
    eval (bind P t Q) (t+q) [] yes = eval P t [] E := by
  rw [eval_bind]
  exact agree P t [] _ E (fun h l => target _ ⟨h,l,rfl⟩)

theorem average (Q : α → Bits c → Plan Bool d k) :
    effect (fun z => bind P t (fun a => Q a z)) (t+q) =
      eval P t [] (fun a => effect (Q a) q) := by
  simp only [effect,eval_bind,scale,eval_sum]

end
end OwfCommit.GuessCircuitDomain
