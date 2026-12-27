import OwfCommit.Circuits.Turing.MathlibTMEquivalence

/-!
# Mathlib's finite support convention

TM0 also admits an ambient label type with only finitely many states
used by the machine. Restricting to a support preserves the tape and
every step count. No reachability test is part of the new table.
-/
namespace OwfCommit.UniformTuringMachine

open CircuitTMReverse (Symbol Word)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Support

variable {Λ : Type} [Inhabited Λ] {S : Set Λ} [Inhabited S]
  {M : TM0.Machine Symbol Λ} (closed : TM0.Supports M S)

def table : TM0.Machine Symbol S := fun q a =>
  match h : M q.1 a with
  | none => none
  | some (p,s) => some (⟨p,closed.2 h q.2⟩,s)

def project (a : TM0.Cfg Symbol S) : TM0.Cfg Symbol Λ := ⟨a.q.1,a.Tape⟩

theorem step (a : TM0.Cfg Symbol S) :
    (TM0.step (table closed) a).map project = TM0.step M (project a) := by
  obtain ⟨q,T⟩ := a
  simp only [TM0.step,table,project]
  split <;> rename_i h <;> simp only [h,Option.map_some,Option.map_none,project]

theorem iterate (a : Option (TM0.Cfg Symbol S)) (k : ℕ) :
    ((advance (table closed))^[k] a).map project = (advance M)^[k] (a.map project) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    cases a with
    | none => rfl
    | some a => exact congrArg ((advance M)^[k]) (step closed a)

theorem runs_iff (initial : (default : S).val = default) (w v : Word) (t : ℕ) :
    Runs (table closed) w v t ↔ Runs M w v t := by
  let a : TM0.Cfg Symbol S := TM0.init (w.map some)
  have same : project a = TM0.init (w.map some) := by
    simp only [a,project,TM0.init,initial]
  have iter (k : ℕ) :
      ((advance (table closed))^[k] (some a)).map project =
        (advance M)^[k] (some (TM0.init (w.map some))) := by
    rw [iterate,Option.map_some,same]
  constructor
  · rintro ⟨z,⟨h⟩,stop,result⟩
    have eq : (advance (table closed))^[h.steps] (some a) = some z := h.evals_in_steps
    have g := iter h.steps
    rw [eq,Option.map_some] at g
    refine ⟨project z,⟨⟨⟨h.steps,g.symm⟩,h.steps_le_m⟩⟩,?_,result⟩
    rw [← step closed,stop]
    rfl
  · rintro ⟨z,⟨h⟩,stop,result⟩
    have eq : (advance M)^[h.steps] (some (TM0.init (w.map some))) = some z :=
      h.evals_in_steps
    obtain ⟨y,run,rfl⟩ := Option.map_eq_some_iff.mp ((iter h.steps).trans eq)
    refine ⟨y,⟨⟨⟨h.steps,run⟩,h.steps_le_m⟩⟩,?_,result⟩
    exact Option.map_eq_none_iff.mp ((step closed y).trans stop)

end Support

theorem supported_iff {X : Type} (r : X → ℕ) (u v : X → Word) :
    (∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Symbol Λ) (S : Set Λ),
      S.Finite ∧ TM0.Supports M S ∧ ∃ c k : ℕ, ∀ x, Runs M (u x) (v x) (c*(r x+1)^k)) ↔
    Polynomial r u v := by
  constructor
  · rintro ⟨Λ,I,M,S,fin,closed,c,k,run⟩
    let _ : Inhabited S := ⟨⟨default,closed.1⟩⟩
    let _ : Fintype S := fin.fintype
    exact of_table (Support.table closed) c k fun x =>
      (Support.runs_iff closed rfl _ _ _).mpr (run x)
  · rintro ⟨Λ,I,M,fin,run⟩
    exact ⟨Λ,I,M,Set.univ,Set.finite_univ,TM0.univ_supports M,run⟩

end OwfCommit.UniformTuringMachine
