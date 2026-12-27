import OwfCommit.Circuits.Inverters.InverterForward
import OwfCommit.Circuits.Inverters.InverterReverse
import OwfCommit.Theorems

/-!
# Uniform circuits as the one-way function hypothesis

Uniformity includes the evaluator's entire NAND netlist. Inverters need
only an upper bound on the length of an image. A normalization is used
only for the existential statement, where a change of width is allowed.
-/
namespace OwfCommit.CircuitInverter

open WordAlgorithmGrowth
open CircuitBoolean (Direct direct_machine_iff)
open FairTapeMachine (Code original)
open UniformInverter (backend inputWord inputWord_length)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

variable {d : ℕ → ℕ} {f : FunctionFamily d}

/-- The same laws on every image, with no postselection on success. -/
theorem law_iff (hd : Poly id d) (p : InverterLaw d) :
    (∃ A : Inverter, A.run d = p) ↔ ∃ B : Code backend d, B.run = p := by
  constructor
  · rintro ⟨A,rfl⟩
    exact to_code A d hd
  · rintro ⟨B,rfl⟩
    exact ⟨ofCode B,ofCode_run B⟩

theorem oneWay_iff (hd : Poly id d) (f : FunctionFamily d) :
    OneWay f ↔ ∀ B : Code backend d, Negligible (inversionProbability f B.run) := by
  refine ⟨fun h => h.original,fun h A => ?_⟩
  obtain ⟨B,e⟩ := to_code A d hd
  rw [← e]
  exact h B

/-- Only the evaluator's action on well-formed inputs is prescribed.
Every circuit in the family is nevertheless defined on all bit strings. -/
def Evaluated (f : FunctionFamily d) : Prop :=
  ∃ F, Direct F ∧ ∀ n x, F (inputWord n x) = List.ofFn (f n x)

theorem evaluated_iff (f : FunctionFamily d) :
    Evaluated f ↔ ∃ M : Machine, ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)) := by
  constructor
  · rintro ⟨F,h,e⟩
    obtain ⟨M,run⟩ := (direct_machine_iff F).mp h
    let N : Machine := ⟨M.program,M.coefficient * 2^M.degree,M.degree⟩
    refine ⟨N,fun n x => ?_⟩
    obtain ⟨a,ok,out⟩ := run (inputWord n x)
    have clock : M.fuel (inputWord n x).length = N.fuel n := by
      rw [inputWord_length,Machine.fuel,show n+1+n+1 = 2*(n+1) by omega,mul_pow,← Nat.mul_assoc]
      rfl
    rw [Machine.run,clock] at ok
    exact ⟨a,ok,out.trans (e n x)⟩
  · rintro ⟨M,run⟩
    let X := Σ n, Bits n
    let u := fun x : X => inputWord x.1 x.2
    let v := fun x : X => List.ofFn (f x.1 x.2)
    have size : Poly (fun x : X => (u x).length) (fun x => x.1) := by
      refine (self _).mono (fun x => ?_)
      rw [show u x = inputWord x.1 x.2 from rfl,inputWord_length]
      omega
    have H := WordAlgorithmInvoke.computes (u := u) (v := v) M (self _) size
      (fun x => run x.1 x.2)
    obtain ⟨F,k,e⟩ := CircuitSimulatorMask.extension (u := u) H
    exact ⟨F,k.direct,fun n x => e ⟨n,x⟩⟩

theorem output_poly (M : Machine)
    (works : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x))) : Poly id d := by
  refine ⟨M.coefficient,M.degree,fun n => ?_⟩
  obtain ⟨a,ok,out⟩ := works n (fun _ => false)
  have b := M.run_bounds ok
  rw [out,List.length_ofFn] at b
  exact b.1.trans b.2

theorem Evaluated.poly (h : Evaluated f) : Poly id d := by
  obtain ⟨M,works⟩ := (evaluated_iff f).mp h
  exact output_poly M works

def OWF (f : FunctionFamily d) : Prop := Evaluated f ∧ OneWay f

theorem OWF.secure (h : OWF f) : IsPostQuantumOWF (original backend d) f := by
  obtain ⟨M,works⟩ := (evaluated_iff f).mp h.1
  exact Theorems.owf_of_total_evaluator M works h.2.original

theorem of_secure (h : IsPostQuantumOWF (original backend d) f) : OneWay f :=
  (oneWay_iff h.outputLength f).mpr h.oneWay

theorem exact_iff (h : Evaluated f) : OWF f ↔ IsPostQuantumOWF (original backend d) f :=
  ⟨OWF.secure,fun H => ⟨h,of_secure H⟩⟩

/-- The left-to-right implication uses normalization and can change both
the function and the width. No normalization is needed in reverse. -/
theorem existence_iff :
    (∃ (w : ℕ → ℕ) (g : FunctionFamily w), IsPostQuantumOWF (original backend w) g) ↔
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w), OWF g := by
  constructor
  · intro h
    obtain ⟨w,g,M,works,security⟩ := Theorems.exists_owf_iff_total_evaluator.mp h
    exact ⟨w,g,(evaluated_iff g).mpr ⟨M,works⟩,
      (oneWay_iff (output_poly M works) g).mpr security⟩
  · rintro ⟨w,g,h⟩
    exact ⟨w,g,h.secure⟩

end OwfCommit.CircuitInverter
