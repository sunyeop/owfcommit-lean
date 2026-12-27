import OwfCommit.Circuits.Turing.TMReverseBudget
import OwfCommit.Circuits.Turing.TMReversePacket

/-! An explicit budget and the raw input on one tape. The machine
halts even at budget zero. At timeout all previously emitted bits are
discarded. The payload may be of arbitrary length. -/
namespace OwfCommit.CircuitTMReverse

open UniformWordMachine (Machine Program Result)

def withBudget (P : Program) := prefixed (compile P) (check P)

theorem packet_halts (P : Program) (k : ℕ) (w : Word) :
    let h := resultAt k (P.run k w)
    (withBudget P).halts ((withBudget P).single (packet k w))
      ⟨h.output,h.steps+k+1⟩ ∧ h.steps+k+1 ≤ 3*k+2 := by
  obtain ⟨run,bound⟩ := clocked_halts P k w
  intro h
  refine ⟨packet_exec (compile P) (check P) w k run,?_⟩
  change h.steps ≤ 2*k+1 at bound
  omega

theorem packet_output (P : Program) (k : ℕ) (w : Word) :
    ∃ cost : ℕ, cost ≤ 3*k+2 ∧
      (withBudget P).halts ((withBudget P).single (packet k w))
        ⟨(P.run k w).map Result.output,cost⟩ := by
  obtain ⟨h,b⟩ := packet_halts P k w
  rw [← result_output k]
  exact ⟨_,b,h⟩

theorem packet_machine (M : Machine) (n : ℕ) (w : Word) :
    ∃ cost : ℕ, cost ≤ (3*M.coefficient+2)*(n+1)^M.degree ∧
      (withBudget M.program).halts ((withBudget M.program).single (packet (M.fuel n) w))
        ⟨(M.run n w).map Result.output,cost⟩ := by
  obtain ⟨t,b,run⟩ := packet_output M.program (M.fuel n) w
  refine ⟨t,b.trans ?_,run⟩
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) _

end OwfCommit.CircuitTMReverse
