import OwfCommit.Circuits.Turing.TMReverseEquivalent
import OwfCommit.Circuits.Turing.TMReverseLayout
import OwfCommit.Circuits.Uniform.ClockEvalPublic

/-!
# Physical Turing generators and uniform NAND computation

The size-indexed theorem uses only the public unary header and charges
time in that size alone. For ordinary string functions the time
parameter is the actual input length. Both equivalences use exactly
the same multitape transducers on the generation and evaluation sides.
-/
namespace OwfCommit.CircuitTMReverse

open UniformWordMachine (Machine Result)
open CircuitBoolean (Layout Clock)
open WordAlgorithmPair (pack)
open WordAlgorithmTotal (report output)
open StackProgramCompose (Outputs)
set_option backward.isDefEq.respectTransparency false

/-- The transition table sees only the input word. The parameter r is
used solely to state the bound on the actual halting time. -/
def Transduces {X : Type} (r : X → ℕ) (u v : X → Word) : Prop :=
  ∃ (T Q : Type) (A : TM T Q) (c k : ℕ), ∀ x, ∃ cost : ℕ, cost ≤ c*(r x+1)^k ∧
    A.halts (A.single (u x)) ⟨some (v x),cost⟩

theorem transduces_iff {X : Type} (r : X → ℕ) (u v : X → Word) :
    Transduces r u v ↔ ∃ M : Machine, ∀ x, Outputs M (r x) (u x) (v x) := by
  constructor
  · rintro ⟨T,Q,A,c,k,ok⟩
    obtain ⟨M,_,_,eq⟩ := stack_machine A c k
    refine ⟨M,fun x => ?_⟩
    obtain ⟨cost,bound,run⟩ := ok x
    have result := eq (r x) (u x)
    rw [(A.run_iff _ _ _).mpr ⟨run,bound⟩] at result
    exact Option.map_eq_some_iff.mp result
  · rintro ⟨M,ok⟩
    refine ⟨_,_,compile M.program,2*M.coefficient,M.degree,fun x => ?_⟩
    rw [Nat.mul_assoc]
    exact total (ok x)

/-- One physical machine emits every wire of every output component
from the input length alone, before any data bits enter the array. -/
def Direct (f : Word → Word) : Prop :=
  ∃ L : ∀ n, Layout n, Uniform (fun n => (L n).encode) ∧
    ∀ w, CircuitNP.decode ((L w.length).run w) = f w

theorem direct_iff (f : Word → Word) : Direct f ↔ CircuitBoolean.Direct f := by
  constructor
  · rintro ⟨L,gen,eq⟩
    obtain ⟨M,ok⟩ := gen.stack
    exact ⟨L,M,ok,eq⟩
  · rintro ⟨L,M,ok,eq⟩
    exact ⟨L,unary_generator ok,eq⟩

theorem direct_tm_iff (f : Word → Word) :
    Direct f ↔ Transduces List.length id f :=
  (direct_iff f).trans ((CircuitBoolean.direct_machine_iff f).trans
    (transduces_iff _ _ _).symm)

/-- A single unclocked machine on 1^n, a delimiter, then the whole
query. Neither the public budget nor the suffix length is an input. -/
def Public (f : ℕ → Word → Word) : Prop :=
  Transduces (X := ℕ × Word) Prod.fst (fun p => pack p.1 p.2) (fun p => f p.1 p.2)

theorem public_iff (f : ℕ → Word → Word) :
    Public f ↔ ∃ M : Machine, ∀ n w, Outputs M n (pack n w) (f n w) := by
  rw [Public,transduces_iff]
  exact ⟨fun ⟨M,h⟩ => ⟨M,fun n w => h (n,w)⟩,fun ⟨M,h⟩ => ⟨M,fun p => h p.1 p.2⟩⟩

namespace ArrayClock

/-- The layout, public width and every query are preserved in this
direction. Only the generator implementation changes. -/
theorem represented (D : ArrayClock) : ∃ C : Clock, ofClock C = D := by
  obtain ⟨M,ok⟩ := D.uniform.stack
  exact ⟨⟨D.limit,D.layout,M,ok⟩,rfl⟩

theorem run_iff (g : ℕ → Word → Option Result) :
    (∃ D : ArrayClock, D.run = g) ↔ ∃ C : Clock, C.run = g := by
  constructor
  · rintro ⟨D,rfl⟩
    obtain ⟨C,rfl⟩ := D.represented
    exact ⟨C,rfl⟩
  · rintro ⟨C,rfl⟩
    exact ⟨ofClock C,rfl⟩

theorem value_iff (g : ℕ → Word → Word) :
    (∃ D : ArrayClock, D.value = g) ↔ ∃ C : Clock, C.value = g := by
  constructor
  · rintro ⟨D,rfl⟩
    obtain ⟨C,rfl⟩ := D.represented
    exact ⟨C,rfl⟩
  · rintro ⟨C,rfl⟩
    exact ⟨ofClock C,rfl⟩

theorem public_report_iff (g : ℕ → Word → Option Result) :
    (∃ D : ArrayClock, D.run = g) ↔ Public (fun n w => report (g n w)) :=
  (run_iff g).trans ((Clock.public_report_iff g).trans (public_iff _).symm)

theorem public_value_iff (g : ℕ → Word → Word) :
    (∃ D : ArrayClock, D.value = g) ↔ Public g :=
  (value_iff g).trans ((Clock.public_value_iff g).trans (public_iff _).symm)

/-- A public parameter cannot be silently supplied to the query
transducer. Without its header, parity separates the two conventions. -/
theorem hidden_parameter_separation :
    ∃ D : ArrayClock, (∀ n w, D.run n w = some ⟨[decide (n % 2 = 0)],1⟩) ∧
      ∀ (M : Machine) w k, ∃ n ≥ k, D.value n w ≠ output (M.run n w) := by
  obtain ⟨C,a,b⟩ := Clock.hidden_parameter_separation
  exact ⟨ofClock C,a,b⟩

end ArrayClock
end OwfCommit.CircuitTMReverse
