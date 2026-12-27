import OwfCommit.Circuits.Adaptive.InverterCompiler
import OwfCommit.Circuits.Inverters.OWF

/-!
# The same one-wayness hypothesis for adaptive data circuits

For a fixed public tape width the translations preserve the entire
output law on every payload. The image width need not be computable or
polynomially bounded when comparing with fixed-wiring inverters. The
additional width bound is used only by the finite-program translation.

Adaptivity here consists of computational basis measurements, fresh
record bits, NAND processing, and guarded finite words on the original
data wires. The readout is a fixed flag and contiguous candidate field.
-/
namespace OwfCommit.CircuitAdaptiveInverter

open CircuitInverter (Input Evaluated)
open FairTapeMachine (Code original)
open UniformInverter (backend)
open WordAlgorithmGrowth (Poly)

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d}

/-- Equality even with the coins fixed, before averaging and including
the failure symbol. Both directions preserve the exact tape width. -/
theorem execute_iff (coins : ℕ → ℕ) (p : ∀ x : Input, PMF (Option (Bits x.1))) :
    (∃ A : Inverter, A.coins = coins ∧ A.execute = p) ↔
    ∃ B : CircuitInverter.Inverter, B.coins = coins ∧ B.execute = p := by
  constructor
  · rintro ⟨A,e,rfl⟩
    exact ⟨A.fixed,e,funext A.fixed_execute⟩
  · rintro ⟨B,e,rfl⟩
    exact ⟨ofFixed B,e,funext (ofFixed_execute B)⟩

theorem law_iff (p : InverterLaw d) :
    (∃ A : Inverter, A.run d = p) ↔
    ∃ B : CircuitInverter.Inverter, B.run d = p := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨A.fixed,A.fixed_run d⟩
  · rintro ⟨B,rfl⟩
    exact ⟨ofFixed B,ofFixed_run B d⟩

theorem code_law_iff (hd : Poly id d) (p : InverterLaw d) :
    (∃ A : Inverter, A.run d = p) ↔ ∃ B : Code backend d, B.run = p :=
  (law_iff p).trans (CircuitInverter.law_iff hd p)

theorem to_code (A : Inverter) (hd : Poly id d) :
    ∃ B : Code backend d, B.run = A.run d :=
  (code_law_iff hd _).mp ⟨A,rfl⟩

theorem inversion_eq (A : Inverter) (f : FunctionFamily d) :
    inversionProbability f (A.fixed.run d) = inversionProbability f (A.run d) := by
  rw [A.fixed_run]

def OneWay (f : FunctionFamily d) : Prop :=
  ∀ A : Inverter, Negligible (inversionProbability f (A.run d))

/-- The fixed-wiring assumption already covers the full adaptive source
class above, with no loss in the success bound. -/
theorem of_fixed (h : CircuitInverter.OneWay f) : OneWay f := by
  intro A
  rw [← inversion_eq A f]
  exact h A.fixed

theorem OneWay.fixed (h : OneWay f) : CircuitInverter.OneWay f := by
  intro B
  rw [← ofFixed_run B d]
  exact h (ofFixed B)

theorem oneWay_iff (f : FunctionFamily d) :
    OneWay f ↔ CircuitInverter.OneWay f :=
  ⟨OneWay.fixed,of_fixed⟩

theorem code_oneWay_iff (hd : Poly id d) (f : FunctionFamily d) :
    OneWay f ↔ ∀ B : Code backend d, Negligible (inversionProbability f B.run) :=
  (oneWay_iff f).trans (CircuitInverter.oneWay_iff hd f)

def OWF (f : FunctionFamily d) : Prop := Evaluated f ∧ OneWay f

theorem owf_iff (f : FunctionFamily d) : OWF f ↔ CircuitInverter.OWF f :=
  and_congr_right fun _ => oneWay_iff f

theorem OWF.fixed (h : OWF f) : CircuitInverter.OWF f :=
  (owf_iff f).mp h

theorem OWF.secure (h : OWF f) : IsPostQuantumOWF (original backend d) f :=
  h.fixed.secure

theorem of_secure (h : IsPostQuantumOWF (original backend d) f) : OneWay f :=
  of_fixed (CircuitInverter.of_secure h)

theorem exact_iff (h : Evaluated f) :
    OWF f ↔ IsPostQuantumOWF (original backend d) f :=
  (owf_iff f).trans (CircuitInverter.exact_iff h)

/-- As in the fixed-wiring theorem, the forward existential implication
may normalize the evaluator and hence change the width. -/
theorem existence_iff :
    (∃ (w : ℕ → ℕ) (g : FunctionFamily w), IsPostQuantumOWF (original backend w) g) ↔
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w), OWF g := by
  rw [CircuitInverter.existence_iff]
  exact exists_congr fun _ => exists_congr fun g => (owf_iff g).symm

end OwfCommit.CircuitAdaptiveInverter
