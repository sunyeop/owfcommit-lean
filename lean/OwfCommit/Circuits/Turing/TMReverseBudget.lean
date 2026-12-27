import OwfCommit.Circuits.Turing.TMReverseSimulation
import OwfCommit.Circuits.Turing.TMReverseClock

/-! Executing an arbitrary bounded stack computation on a multitape
Turing transducer with an explicit unary budget. All runs terminate,
including attempts that exceed the supplied budget. -/
namespace OwfCommit.CircuitTMReverse

open UniformWordMachine (Program Machine Result)
set_option backward.isDefEq.respectTransparency false

def resultAt (k : ℕ) : Option Result → Halt
  | none => ⟨none,2*k+1⟩
  | some r => realized r

theorem result_output (k : ℕ) (v : Option Result) :
    (resultAt k v).output = v.map Result.output := by cases v <;> rfl

variable (P : Program)

def check (q : Control P) : Bool := !q.2

def clocked := timed (compile P) (check P)

def input (k : ℕ) (w : Word) : Option (Track P) → Word :=
  extend ((compile P).single w) (List.replicate k true)

theorem clocked_start (k : ℕ) (w : Word) :
    (clocked P).start (input P k w) = attach (embed P (P.start w)) k := by
  rw [← start]
  unfold clocked TM.start attach
  congr 1
  funext i
  cases i <;> rfl

theorem eval_clocked (k : ℕ) (x : UniformWordMachine.Config P) :
    (clocked P).eval (2*k+1) (attach (embed P x) k) =
      some (resultAt k (P.eval k x)) := by
  unfold clocked
  induction k generalizing x with
  | zero =>
    rw [TM.eval,exhausted _ _ _ rfl]
    rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,TM.eval,consume _ _ _ _ rfl,Program.eval]
    cases op : P.step x with
    | halt =>
      rw [halt op]
      rfl
    | advance y b =>
      obtain ⟨mid,phase,first,second⟩ := advance op
      have skip : check P mid.state = false := by simp [check,phase]
      simp only [first,after]
      rw [TM.eval,preserve _ _ _ _ skip,second]
      simp only [after,ih]
      cases done : P.eval k y with
      | none =>
        simp [resultAt,Halt.prepend]
        omega
      | some r =>
        exact congrArg some (realized_prepend b r (positive done)).symm

theorem run_clocked (k : ℕ) (w : Word) :
    (clocked P).run (2*k+1) (input P k w) = some (resultAt k (P.run k w)) := by
  rw [TM.run,clocked_start,eval_clocked]
  rfl

/-- A physical execution, with no external cutoff in the conclusion. The
input uses two tapes, containing the original word and exactly k marks. -/
theorem clocked_halts (k : ℕ) (w : Word) :
    (clocked P).halts (input P k w) (resultAt k (P.run k w)) ∧
      (resultAt k (P.run k w)).steps ≤ 2*k+1 :=
  ((clocked P).run_iff _ _ _).mp (run_clocked P k w)

theorem clocked_output (k : ℕ) (w : Word) :
    ∃ cost : ℕ, cost ≤ 2*k+1 ∧
      (clocked P).halts (input P k w) ⟨(P.run k w).map Result.output,cost⟩ := by
  obtain ⟨h,b⟩ := clocked_halts P k w
  rw [← result_output k]
  exact ⟨_,b,h⟩

theorem machine_clocked (M : Machine) (n : ℕ) (w : Word) :
    ∃ cost : ℕ, cost ≤ (2*M.coefficient+1)*(n+1)^M.degree ∧
      (clocked M.program).halts (input M.program (M.fuel n) w)
        ⟨(M.run n w).map Result.output,cost⟩ := by
  obtain ⟨t,b,run⟩ := clocked_output M.program (M.fuel n) w
  refine ⟨t,b.trans ?_,run⟩
  rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _

end OwfCommit.CircuitTMReverse
