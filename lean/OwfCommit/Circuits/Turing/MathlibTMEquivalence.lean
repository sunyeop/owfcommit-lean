import OwfCommit.Circuits.Turing.MathlibTMProgram
import OwfCommit.Circuits.Turing.MathlibTMSize

/-!
# Polynomial-time TM0 transductions and uniform NAND circuits

The two compilers have no clock on their tapes. The hypotheses on
lengths are automatic for ordinary word functions and unary generators.
On these domains, the external Mathlib definition agrees with the
multitape model, the stack programs and the fixed-layout NAND definition.
-/
namespace OwfCommit.UniformTuringMachine

open CircuitTMReverse (Word Symbol Transduces Uniform Direct)
open WordAlgorithmGrowth (Poly self const)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2400

theorem Runs.more {Λ : Type} [Inhabited Λ] {M : TM0.Machine Symbol Λ}
    {w v : Word} {t t' : ℕ} (h : Runs M w v t) (le : t ≤ t') : Runs M w v t' := by
  obtain ⟨z,⟨e⟩,stop,res⟩ := h
  exact ⟨z,⟨⟨e.toEvalsTo,e.steps_le_m.trans le⟩⟩,stop,res⟩

variable {X : Type} {r : X → ℕ} {u v : X → Word}

theorem clock_poly (M : Machine) (input : Poly r (fun x => (u x).length)) :
    Poly r (fun x => Back.clock M.program (u x).length (M.fuel (r x))) := by
  have fuel : Poly r (fun x => M.fuel (r x)) := ⟨M.coefficient,M.degree,fun _ => le_rfl⟩
  have length := (input.add (const r (M.program.extraStacks+1))).add fuel
  exact fuel.mul (((const r 5).mul length).add (const r 6))

theorem of_machine (M : Machine) (input : Poly r (fun x => (u x).length))
    (h : ∀ x, Outputs M (r x) (u x) (v x)) : Polynomial r u v := by
  obtain ⟨c,k,bound⟩ := clock_poly M input
  refine of_table (Back.machine M.program) c k fun x => ?_
  obtain ⟨a,run,result⟩ := h x
  rw [← result]
  exact (Back.run M.program (fuel := M.fuel (r x)) run).more (bound x)

theorem machine_iff (input : Poly r (fun x => (u x).length)) :
    Polynomial r u v ↔ ∃ M : Machine, ∀ x, Outputs M (r x) (u x) (v x) :=
  ⟨fun p => p.machine input,fun ⟨M,h⟩ => of_machine M input h⟩

theorem transduces_iff (input : Poly r (fun x => (u x).length)) :
    Polynomial r u v ↔ Transduces r u v :=
  (machine_iff input).trans (CircuitTMReverse.transduces_iff r u v).symm

theorem unary_iff (f : ℕ → Word) :
    Polynomial id (fun n => List.replicate n true) f ↔ Uniform f :=
  transduces_iff (by simp only [List.length_replicate]; exact self id)

theorem direct_iff (f : Word → Word) :
    Polynomial List.length id f ↔ Direct f :=
  (transduces_iff (u := id) (r := List.length) (self _)).trans
    (CircuitTMReverse.direct_tm_iff f).symm

theorem nand_iff (f : Word → Word) :
    Polynomial List.length id f ↔ CircuitBoolean.Direct f :=
  (direct_iff f).trans (CircuitTMReverse.direct_iff f)

theorem computes_iff (f : Word → Word) :
    Polynomial List.length id f ↔ WordAlgorithmCalc.Computes List.length id f :=
  (nand_iff f).trans ((CircuitBoolean.direct_iff f).trans (CircuitBoolean.uniform_iff f))

/-- The interface can be stated using only Mathlib notions on the
machine side. One finite table works for every input length. -/
theorem external_iff_direct (f : List Bool → List Bool) :
    (∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine (Option Bool) Λ),
      Finite Λ ∧ ∃ c k : ℕ, ∀ w : List Bool, ∃ z : TM0.Cfg (Option Bool) Λ,
        Nonempty (StateTransition.EvalsToInTime (TM0.step M) (TM0.init (w.map some))
          (some z) (c*(w.length+1)^k)) ∧
        TM0.step M z = none ∧ z.Tape.right₀ = ListBlank.mk ((f w).map some)) ↔
    CircuitBoolean.Direct f :=
  nand_iff f

end OwfCommit.UniformTuringMachine
