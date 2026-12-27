import OwfCommit.Circuits.Turing.MathlibTMRun
import OwfCommit.Circuits.Turing.TMReverseFamilies

/-!
# Polynomial TM0 functions, NAND arrays and unary generators

The ordinary input-size convention automatically bounds the output.
When the time parameter is smaller than the input, a TM0 may leave the
whole input untouched on its right tape. In this case the output length
condition for an explicitly emitting transducer is necessary and sufficient.
-/
namespace OwfCommit.UniformTuringMachine

open CircuitTMReverse (Word Symbol TM Transduces Direct Uniform Public ArrayClock
  direct_tm_iff transduces_iff)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmPair (pack pack_len)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2200

/-- The table and its finite control are fixed. Only the word `u x`
appears on the tape, and `r x` is used solely in the external time bound. -/
def Polynomial {X : Type} (r : X → ℕ) (u v : X → Word) : Prop :=
  ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Symbol Λ),
    Finite Λ ∧ ∃ c k : ℕ, ∀ x, Runs M (u x) (v x) (c*(r x+1)^k)

variable {X : Type} {r : X → ℕ} {u v : X → Word}

theorem of_table {Λ : Type} [Inhabited Λ] [Finite Λ]
    (M : TM0.Machine Symbol Λ) (c k : ℕ)
    (run : ∀ x, Runs M (u x) (v x) (c*(r x+1)^k)) :
    Polynomial r u v :=
  ⟨Λ,inferInstance,M,inferInstance,c,k,run⟩

theorem Polynomial.length (h : Polynomial r u v) (input : Poly r (fun x => (u x).length)) :
    Poly r (fun x => (v x).length) := by
  obtain ⟨_,_,M,_,c,k,run⟩ := h
  have t : Poly r (fun x => c*(r x+1)^k) := ⟨c,k,fun _ => le_rfl⟩
  exact (input.add t).mono fun x => (run x).length

theorem Polynomial.emit (h : Polynomial r u v) (output : Poly r (fun x => (v x).length)) :
    Transduces r u v := by
  obtain ⟨Λ,I,M,fin,c,k,run⟩ := h
  let _ : Fintype Λ := Fintype.ofFinite Λ
  have t : Poly r (fun x => c*(r x+1)^k) := ⟨c,k,fun _ => le_rfl⟩
  obtain ⟨a,b,bound⟩ := (t.add output).add (const r 1)
  refine ⟨Unit,Option Λ,compile M,a,b,fun x => ?_⟩
  obtain ⟨cost,le,halt⟩ := (run x).emits
  exact ⟨cost,le.trans (bound x),halt⟩

theorem output_needed (h : Transduces r u v) : Poly r (fun x => (v x).length) := by
  obtain ⟨_,_,_,c,k,run⟩ := h
  refine ⟨c,k,fun x => ?_⟩
  obtain ⟨_,le,done⟩ := run x
  exact (Nat.le_succ _).trans ((TM.Executes.length done).trans le)

theorem Polynomial.emit_iff (h : Polynomial r u v) :
    Transduces r u v ↔ Poly r (fun x => (v x).length) :=
  ⟨output_needed,h.emit⟩

theorem Polynomial.transduces (h : Polynomial r u v) (input : Poly r (fun x => (u x).length)) :
    Transduces r u v :=
  h.emit (h.length input)

theorem Polynomial.machine (h : Polynomial r u v) (input : Poly r (fun x => (u x).length)) :
    ∃ P : Machine, ∀ x, Outputs P (r x) (u x) (v x) :=
  (transduces_iff _ _ _).mp (h.transduces input)

theorem Polynomial.direct {f : Word → Word} (h : Polynomial List.length id f) :
    Direct f :=
  (direct_tm_iff f).mpr (h.transduces (self _))

theorem Polynomial.nand {f : Word → Word} (h : Polynomial List.length id f) :
    CircuitBoolean.Direct f :=
  (CircuitTMReverse.direct_iff f).mp h.direct

theorem Polynomial.unary {f : ℕ → Word}
    (h : Polynomial id (fun n => List.replicate n true) f) : Uniform f :=
  h.transduces (by simp only [List.length_replicate]; exact self id)

theorem public_iff_length (f : ℕ → Word → Word)
    (h : Polynomial (X := ℕ × Word) Prod.fst (fun p => pack p.1 p.2) (fun p => f p.1 p.2)) :
    (∃ D : ArrayClock, D.value = f) ↔
      Poly (X := ℕ × Word) Prod.fst (fun p => (f p.1 p.2).length) :=
  (ArrayClock.public_value_iff f).trans h.emit_iff

/-- A zero-step machine leaves a possibly unbounded input on its right
tape. It witnesses why a public header alone cannot bound copying time. -/
theorem public_separation :
    Polynomial (X := ℕ × Word) Prod.fst (fun p => pack p.1 p.2) (fun p => pack p.1 p.2) ∧
    ¬ Public pack := by
  constructor
  · let M : TM0.Machine Symbol Unit := fun _ _ => none
    refine of_table M 0 0 fun p => ?_
    let z : TM0.Cfg Symbol Unit := TM0.init ((pack p.1 p.2).map some)
    exact ⟨z,⟨⟨⟨0,rfl⟩,Nat.zero_le _⟩⟩,rfl,Tape.mk'_right₀ _ _⟩
  · intro h
    obtain ⟨c,k,le⟩ := output_needed h
    have bad : (pack 0 (List.replicate c false)).length ≤ c * (0+1)^k :=
      le (0,List.replicate c false)
    simp [pack_len] at bad

end OwfCommit.UniformTuringMachine
