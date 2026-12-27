import OwfCommit.Machines.StackPrograms.Pipe
import OwfCommit.Machines.StackPrograms.Embed

/-! Polynomial clock for composing a machine with a length-clocked postprocessor. -/
namespace OwfCommit.StackProgramCompose

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open StackProgramPipe StackProgramEmbed
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def Outputs (M : Machine) (n : ℕ) (u w : Word) : Prop :=
  ∃ a, M.run n u = some a ∧ a.output = w

def joined (A B : Machine) (P : Program) : Machine :=
  ⟨P,3*A.coefficient+B.coefficient*(A.coefficient+1)^B.degree+2,A.degree*(B.degree+1)⟩

theorem monotone (M : Machine) : Monotone M.fuel := by
  intro x y e
  unfold Machine.fuel
  gcongr

theorem fuel_join (A B : Machine) (P : Program) (n : ℕ) :
    3*A.fuel n + B.fuel (A.fuel n) + 2 ≤ (joined A B P).fuel n := by
  let x := (n+1)^A.degree
  have pos : 1 ≤ x := Nat.one_le_pow _ _ (by omega)
  have inc : A.fuel n+1 ≤ (A.coefficient+1)*x := by
    change A.coefficient*x+1 ≤ _
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have second : B.fuel (A.fuel n) ≤ B.coefficient*(A.coefficient+1)^B.degree*x^(B.degree+1) := by
    unfold Machine.fuel
    rw [Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left B.coefficient (Nat.pow_le_pow_left inc _))
      (by rw [mul_pow]; gcongr; omega)
  have first : 3*A.fuel n ≤ 3*A.coefficient*x^(B.degree+1) := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right pos (by omega : 1 ≤ B.degree+1))
  have last : 2 ≤ 2*x^(B.degree+1) := Nat.le_mul_of_pos_right 2 (by positivity)
  change _ ≤ (3*A.coefficient+B.coefficient*(A.coefficient+1)^B.degree+2) *
    (n+1)^(A.degree*(B.degree+1))
  rw [pow_mul,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add first second) last

theorem compose (A B : Machine) : ∃ C : Machine, ∀ {n u v w},
    Outputs A n u v → Outputs B v.length v w → Outputs C n u w := by
  obtain ⟨P,comp⟩ := compile (pipe (embed A.program) 0 (embed B.program)) (Sum.inl 0)
  refine ⟨joined A B P,?_⟩
  rintro n u v w ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  obtain ⟨σ,sa⟩ := run_embed _ ha
  obtain ⟨τ,sb⟩ := run_embed _ hb
  obtain ⟨o,hout,eq⟩ := comp (pipe_run sa sb)
  refine ⟨o,Program.run_more_fuel _ hout ?_,eq⟩
  obtain ⟨la,ka⟩ := A.run_bounds ha
  have kb := (B.run_bounds hb).2.trans (monotone B (la.trans ka))
  apply le_trans _ (fuel_join A B P n)
  omega

end OwfCommit.StackProgramCompose
