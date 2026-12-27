import OwfCommit.Circuits.Inverters.FlagReserve
import OwfCommit.Circuits.Inverters.FlagRelease

/-!
# Equality of the output distributions, including failure

The translations treat the success bit and candidate as a single measured
register. This preserves their correlations. The flag may depend on the
measurement outcome even for a fixed input image.
-/
namespace OwfCommit.FlaggedInverter

open CircuitStandard (Width)
open CanonicalCircuit (Evaluated)
open UniformInverter (backend)
open FairTapeMachine (Code original)

noncomputable section
set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d}

theorem standard_iff (h : Width d) (p : InverterLaw d) :
    (∃ A : Flagged d, A.run = p) ↔ ∃ B : CircuitStandard.Circuit d, B.run = p := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨(A.toFrontier h).toStandard,A.toFrontier_run h⟩
  · rw [← CircuitStandard.normalized_law_iff]
    rintro ⟨B,port,fit,rfl⟩
    let T := FrontierCircuit.Family.ofStandard B fit
    exact ⟨Flagged.ofFrontier T,(Flagged.ofFrontier_run T).trans (ofStandard_eq B fit port)⟩

/--
For a uniformly generated image width, flagged circuits and finite
inverters realize the same distributions of optional candidates.
-/
theorem law_iff (h : Width d) (p : InverterLaw d) :
    (∃ A : Flagged d, A.run = p) ↔ ∃ B : Code backend d, B.run = p :=
  (standard_iff h p).trans (CircuitStandard.law_iff h p)

/--
Deferring adaptive measurements preserves the distribution of the reported
candidate or failure for every input.
-/
theorem adaptive_law_iff (h : Width d) (p : InverterLaw d) :
    (∃ A : Flagged d, A.run = p) ↔
      ∃ B : CircuitAdaptiveInverter.Inverter, B.run d = p :=
  (standard_iff h p).trans (CircuitStandard.adaptive_law_iff h p)

theorem of_code (h : Evaluated f) (B : Code backend d) :
    ∃ A : Flagged d, ∀ n y, A.run n y = B.run n y := by
  obtain ⟨A,e⟩ := (law_iff h.width B.run).mpr ⟨B,rfl⟩
  exact ⟨A,fun n y => congrFun (congrFun e n) y⟩

theorem to_code (h : Evaluated f) (A : Flagged d) :
    ∃ B : Code backend d, ∀ n y, B.run n y = A.run n y := by
  obtain ⟨B,e⟩ := (law_iff h.width A.run).mp ⟨A,rfl⟩
  exact ⟨B,fun n y => congrFun (congrFun e n) y⟩

def Hard (f : FunctionFamily d) : Prop :=
  ∀ A : Flagged d, Negligible (inversionProbability f A.run)

theorem hard_iff (f : FunctionFamily d) (hd : Width d) :
    Hard f ↔ CircuitStandard.OneWay f := by
  constructor
  · intro h B
    obtain ⟨A,e⟩ := (standard_iff hd B.run).mpr ⟨B,rfl⟩
    rw [← e]
    exact h A
  · intro h A
    obtain ⟨B,e⟩ := (standard_iff hd A.run).mp ⟨A,rfl⟩
    rw [← e]
    exact h B

/--
A success flag does not change the hardness assumption. Returning a
candidate even on an aborted branch can only increase inversion success.
-/
theorem total_iff (f : FunctionFamily d) (hd : Width d) :
    Hard f ↔ CanonicalCircuit.Hard f :=
  (hard_iff f hd).trans ((CircuitStandard.hard_iff f).symm.trans
    ((FrontierCircuit.hard_iff f).symm.trans (CanonicalCircuit.hard_iff f hd).symm))

/--
For a family with an exact evaluator, hardness against flagged inverters
is equivalent to machine one-wayness.
-/
theorem exact_iff (h : Evaluated f) :
    Hard f ↔ IsPostQuantumOWF (original backend d) f :=
  (total_iff f h.width).trans (CanonicalCircuit.exact_iff h)

end
end OwfCommit.FlaggedInverter
