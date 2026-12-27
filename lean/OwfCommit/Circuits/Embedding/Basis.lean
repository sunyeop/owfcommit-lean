import OwfCommit.Circuits.Embedding.BasisForward
import OwfCommit.Circuits.Embedding.BasisReverse
import OwfCommit.Circuits.Adaptive.Inverter
import OwfCommit.Circuits.Inverters.InverterBudget

/-!
# The one-wayness hypothesis with unary-only generation and final measurement

A plain gate list, a classically enabled array, the adaptive source, and
the original fair-tape program give exactly the same laws on every image
when the image width is generated. A deterministic evaluator supplies
this width automatically. A plain family supplies it in its description.
-/
namespace OwfCommit.CircuitBasis

open CircuitInverter (Sized Evaluated)
open CircuitInverterBudget (sized_of_evaluated)
open FairTapeMachine (Code original)
open UniformInverter (backend)

variable {d : ℕ → ℕ} {f : FunctionFamily d}

theorem law_iff (D : Sized d) (p : InverterLaw d) :
    (∃ B : Family d, B.run = p) ↔ ∃ C : Code backend d, C.run = p := by
  constructor
  · rintro ⟨B,rfl⟩
    exact B.to_code
  · rintro ⟨C,rfl⟩
    exact of_code D C

theorem adaptive_law_iff (D : Sized d) (p : InverterLaw d) :
    (∃ B : Family d, B.run = p) ↔
    ∃ A : CircuitAdaptiveInverter.Inverter, A.run d = p :=
  (law_iff D p).trans (CircuitAdaptiveInverter.code_law_iff D.poly p).symm

theorem oneWay_iff (D : Sized d) (f : FunctionFamily d) :
    OneWay f ↔ ∀ C : Code backend d, Negligible (inversionProbability f C.run) := by
  constructor
  · intro h C
    obtain ⟨B,e⟩ := of_code D C
    rw [← e]
    exact h B
  · intro h B
    obtain ⟨C,e⟩ := B.to_code
    rw [← e]
    exact h C

theorem adaptive_iff (D : Sized d) (f : FunctionFamily d) :
    OneWay f ↔ CircuitAdaptiveInverter.OneWay f :=
  (oneWay_iff D f).trans (CircuitAdaptiveInverter.code_oneWay_iff D.poly f).symm

theorem owf_iff (f : FunctionFamily d) :
    OWF f ↔ CircuitAdaptiveInverter.OWF f :=
  and_congr_right fun h => adaptive_iff (sized_of_evaluated h) f

theorem OWF.adaptive (h : OWF f) : CircuitAdaptiveInverter.OWF f :=
  (owf_iff f).mp h

theorem OWF.secure (h : OWF f) : IsPostQuantumOWF (original backend d) f :=
  h.adaptive.secure

theorem exact_iff (h : Evaluated f) :
    OWF f ↔ IsPostQuantumOWF (original backend d) f :=
  (owf_iff f).trans (CircuitAdaptiveInverter.exact_iff h)

/-- In the original-to-circuit direction the evaluator can be normalized,
which can change the function and its image length. -/
theorem existence_iff :
    (∃ (w : ℕ → ℕ) (g : FunctionFamily w), IsPostQuantumOWF (original backend w) g) ↔
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w), OWF g := by
  rw [CircuitAdaptiveInverter.existence_iff]
  exact exists_congr fun _ => exists_congr fun g => (owf_iff g).symm

end OwfCommit.CircuitBasis
