import OwfCommit.Circuits.Turing.TMReverseBase

/-! In the multitape model at most one bit is written per nonhalting
move. Hence a unary generator inherently bounds its description lengths,
including the case of rejecting and immediately halting computations. -/
namespace OwfCommit.CircuitTMReverse

variable {T Q : Type} {A : TM T Q}

theorem TM.Executes.length {x : Config T Q} {h : Halt} (run : A.Executes x h) :
    (h.output.getD []).length + 1 ≤ h.steps := by
  induction run with
  | stop done =>
    rename_i x ok
    cases ok <;> exact le_rfl
  | @next x y b h step tail ih =>
    rcases h with ⟨v,t⟩
    cases b <;> cases v <;> simp [Halt.prepend] at ih ⊢ <;> omega

theorem Uniform.length {family : ℕ → Word} (h : Uniform family) :
    ∃ c k : ℕ, ∀ n, (family n).length+1 ≤ c*(n+1)^k := by
  obtain ⟨T,Q,A,c,k,ok⟩ := h
  refine ⟨c,k,fun n => ?_⟩
  obtain ⟨_,bound,run⟩ := ok n
  exact (TM.Executes.length run).trans bound

end OwfCommit.CircuitTMReverse
