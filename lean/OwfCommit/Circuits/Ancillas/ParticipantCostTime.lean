import OwfCommit.Circuits.Adaptive.VerifierCost

/-!
# Exact elapsed transitions of each participant control

The polynomial TM0 clock is an upper bound. A halting run has a unique
number of transitions to its terminal configuration. Extract that number
for the very same table, input and output as in the uniformity witness.
-/
namespace OwfCommit.CircuitFreshParticipant.Timing

open AdaptiveVerifier (Control)
open UniformTuringMachine (Runs advance stuck)
open CircuitTMReverse (Symbol)
open WordAlgorithmGrowth (Poly)
open Turing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000

variable {X : Type} {r : X → ℕ} {u v : X → Message} (T : Control r u v)

def Finished (x : X) (k : ℕ) : Prop :=
  letI := T.start
  ∃ z : TM0.Cfg Symbol T.State,
    (advance T.table)^[k] (some (TM0.init ((u x).map some))) = some z ∧
    TM0.step T.table z = none ∧ z.Tape.right₀ = ListBlank.mk ((v x).map some)

theorem bounded (x : X) : ∃ k, Finished T x k ∧ k ≤ T.clock (r x) := by
  obtain ⟨z,⟨e⟩,stop,out⟩ := T.runs x
  exact ⟨e.steps,⟨z,e.evals_in_steps,stop,out⟩,e.steps_le_m⟩

private theorem before {x : X} {j k : ℕ} (h : Finished T x j) (g : Finished T x k) :
    k ≤ j := by
  by_contra! lt
  let _ := T.start
  obtain ⟨z,run,stop,_⟩ := h
  obtain ⟨y,next,_,_⟩ := g
  have last : (advance T.table)^[j+1] (some (TM0.init ((u x).map some))) = none := by
    rw [Function.iterate_succ_apply',run]
    exact stop
  rw [show k = (k-(j+1))+(j+1) by omega,Function.iterate_add_apply,last,stuck] at next
  contradiction

theorem unique {x : X} {j k : ℕ} (h : Finished T x j) (g : Finished T x k) :
    j = k := Nat.le_antisymm (before T g h) (before T h g)

def elapsed (x : X) := (bounded T x).choose

theorem exact_steps (x : X) : Finished T x (elapsed T x) := (bounded T x).choose_spec.1

theorem elapsed_iff (x : X) (k : ℕ) : Finished T x k ↔ k = elapsed T x :=
  ⟨fun h => unique T h (exact_steps T x),by rintro rfl; exact exact_steps T x⟩

theorem elapsed_le (x : X) : elapsed T x ≤ T.clock (r x) := (bounded T x).choose_spec.2

theorem elapsed_poly : Poly r (elapsed T) := (T.poly.restrict r).mono (elapsed_le T)

theorem elapsed_runs (x : X) :
    @Runs T.State T.start T.table (u x) (v x) (elapsed T x) := by
  obtain ⟨z,run,stop,out⟩ := exact_steps T x
  exact ⟨z,⟨⟨⟨_,run⟩,le_rfl⟩⟩,stop,out⟩

end
end OwfCommit.CircuitFreshParticipant.Timing
