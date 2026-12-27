import OwfCommit.Circuits.Turing.TMReverseReturn
import OwfCommit.Circuits.Turing.TMReverseSimulation

/-!
# Equivalent unary generator classes

Both directions use the very same multitape semantics. No tape count,
clock value or input-dependent transition table is supplied to either
controller. In the converse direction each round costs exactly eight
stack instructions per tape plus three fixed slots.
-/
namespace OwfCommit.CircuitTMReverse

open StackProgramLower (init)
open StackProgramCompose (Outputs)
open UniformWordMachine (Program Result Machine)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {T Q : Type}

namespace Back

def fresh (A : TM T Q) (w : Word) : T → Cells := fun i => Cells.start (A.single w i)

theorem fresh_config (A : TM T Q) (w : Word) :
    repr A.initial (fresh A w) = A.start (A.single w) := by
  simp [repr,fresh,TM.start]

theorem fresh_bank [DecidableEq T] (A : TM T Q) (w : Word) :
    init (A.input,(0 : Fin 3)) w = mem (fresh A w) := by
  funext ⟨i,a⟩
  by_cases e : i = A.input <;> fin_cases a <;>
    simp [init,mem,fresh,image,Cells.start,triple,bits,TM.single,e]

end Back

open Back (fresh fresh_config fresh_bank)

variable (A : TM T Q)

def slowdown : ℕ := 8*@Fintype.card T A.tracks + 3

/-- Exact compilation at every finite cutoff. Both failure to halt and
an explicit rejecting halt yield the empty option on the stack side. -/
theorem stack_program : ∃ P : Program, ∀ k w,
    (P.run (slowdown A*k) w).map Result.output =
      (A.run k (A.single w)).bind Halt.output := by
  let _ := A.eqTrack
  let _ := A.tracks
  let _ := A.states
  let t : Back.Traversal T := ⟨Finset.univ.toList,Finset.nodup_toList _,fun _ => by simp⟩
  have same : slowdown A = Back.stride t := by
    rw [Back.stride_eq]
    simp [slowdown,t]
  obtain ⟨P,ok⟩ := Back.physical (Back.script t A) A.initial (A.input,0)
  refine ⟨P,fun k w => ?_⟩
  rw [same,ok,fresh_bank A w,Back.simulation,fresh_config]
  rfl

theorem stack_machine (c k : ℕ) : ∃ M : Machine,
    M.coefficient = slowdown A*c ∧ M.degree = k ∧ ∀ n w,
    (M.run n w).map Result.output =
      (A.run (c*(n+1)^k) (A.single w)).bind Halt.output := by
  obtain ⟨P,ok⟩ := stack_program A
  refine ⟨⟨P,slowdown A*c,k⟩,rfl,rfl,fun n w => ?_⟩
  simp only [Machine.run,Machine.fuel,Nat.mul_assoc,ok]

/-- The generator runs unclocked on its input. Only its proven
polynomial time bound is used to select the clock of the stack program. -/
theorem Uniform.stack {family : ℕ → Word} (uniform : Uniform family) :
    ∃ M : Machine, ∀ n, Outputs M n (List.replicate n true) (family n) := by
  obtain ⟨T,Q,B,c,k,halts⟩ := uniform
  obtain ⟨M,_,_,eq⟩ := stack_machine B c k
  refine ⟨M,fun n => ?_⟩
  obtain ⟨cost,bound,run⟩ := halts n
  have output := eq n (List.replicate n true)
  rw [(B.run_iff _ _ _).mpr ⟨run,bound⟩] at output
  exact Option.map_eq_some_iff.mp output

theorem uniform_iff (family : ℕ → Word) :
    Uniform family ↔ ∃ M : Machine, ∀ n, Outputs M n (List.replicate n true) (family n) :=
  ⟨Uniform.stack,fun ⟨_,ok⟩ => unary_generator ok⟩

end OwfCommit.CircuitTMReverse
