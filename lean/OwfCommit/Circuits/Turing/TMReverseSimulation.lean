import OwfCommit.Circuits.Turing.TMReverseSteps
import OwfCommit.Machines.StackPrograms.Compose

/-!
# Exact executions of the compiled multitape controller

The evaluator bound here is a mathematical cutoff. It never enters
the transition table. Every successful computation yields a derivation
of the unclocked Turing execution on the original word alone.
-/
namespace OwfCommit.CircuitTMReverse

open UniformWordMachine (Program Machine Result)
open StackProgramCompose (Outputs)
set_option backward.isDefEq.respectTransparency false

def realized (r : Result) : Halt := ⟨some r.output,2*r.steps-1⟩

theorem positive {P : Program} {x : UniformWordMachine.Config P} {r : Result} {k : ℕ}
    (done : P.eval k x = some r) : 0 < r.steps := by
  cases k with
  | zero => simp [Program.eval] at done
  | succ k =>
    rw [Program.eval] at done
    split at done
    · cases done
      exact Nat.zero_lt_one
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp done
      exact Nat.succ_pos _

theorem realized_prepend (b : Option Bool) (r : Result) (pos : 0 < r.steps) :
    realized (Result.prepend b r) = Halt.prepend none (Halt.prepend b (realized r)) := by
  cases b <;> simp [realized,Result.prepend,Halt.prepend] <;> omega

variable (P : Program)

theorem eval_compile (k : ℕ) (x : UniformWordMachine.Config P) :
    (compile P).eval (2*k) (embed P x) = (P.eval k x).map realized := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,Program.eval]
    cases op : P.step x with
    | halt =>
      rw [TM.eval,halt op]
      rfl
    | advance y b =>
      obtain ⟨mid,_,first,second⟩ := advance op
      simp only [TM.eval,first,second,ih]
      cases done : P.eval k y with
      | none => rfl
      | some r =>
        exact congrArg some (realized_prepend b r (positive done)).symm

/-- Exact output, timeout and cost under a mathematical execution cutoff.
The halt consumes one move, after two moves for each nonhalting instruction. -/
theorem run_compile (k : ℕ) (w : Word) :
    (compile P).run (2*k) ((compile P).single w) = (P.run k w).map realized := by
  rw [TM.run,start,eval_compile]
  rfl

theorem timeout_iff (k : ℕ) (w : Word) :
    (compile P).run (2*k) ((compile P).single w) = none ↔ P.run k w = none := by
  rw [run_compile]
  simp

theorem run_output (k : ℕ) (w : Word) :
    ((compile P).run (2*k) ((compile P).single w)).bind Halt.output =
      (P.run k w).map Result.output := by
  rw [run_compile]
  cases P.run k w <;> rfl

theorem terminates {k : ℕ} {w : Word} {r : Result} (done : P.run k w = some r) :
    (compile P).halts ((compile P).single w) (realized r) ∧
      (realized r).steps ≤ 2*k :=
  ((compile P).run_iff _ _ _).mp (by rw [run_compile,done]; rfl)

theorem total {M : Machine} {n : ℕ} {w v : Word} (ok : Outputs M n w v) :
    ∃ cost : ℕ, cost ≤ 2*M.fuel n ∧
      (compile M.program).halts ((compile M.program).single w) ⟨some v,cost⟩ := by
  obtain ⟨r,run,rfl⟩ := ok
  obtain ⟨halts,bound⟩ := terminates M.program run
  exact ⟨_,bound,halts⟩

/-- Unary-input circuit generators that already halt need no auxiliary
input and no physical clock. The same transition table works for all n. -/
theorem unary_generator {M : Machine} {family : ℕ → Word}
    (ok : ∀ n, Outputs M n (List.replicate n true) (family n)) :
    Uniform family := by
  refine ⟨_,_,compile M.program,2*M.coefficient,M.degree,fun n => ?_⟩
  rw [Nat.mul_assoc]
  exact total (ok n)

end OwfCommit.CircuitTMReverse
