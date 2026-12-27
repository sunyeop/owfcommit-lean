import OwfCommit.Circuits.Uniform.CanonicalRelease

/-!
# Equivalence of overlapping and reserved input and output registers

A circuit with reserved fields can be converted to an overlapping layout
without a separate algorithm for the image width. The reverse construction
uses the width to allocate the reserved fields. Exact evaluation provides the
required width algorithm.
-/
namespace OwfCommit.CanonicalCircuit

open CircuitStandard (Width)
open UniformInverter (backend)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {d : ℕ → ℕ} {f : FunctionFamily d}

/--
With a uniformly generated image width, the two layouts realize the same
candidate distributions on every image.
-/
theorem law_iff (h : Width d) (p : ∀ n, Bits (d n) → PMF (Bits n)) :
    (∃ A : Family d, A.answers = p) ↔ ∃ B : FrontierCircuit.Family d, B.answers = p := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨A.toFrontier h,A.toFrontier_answers h⟩
  · rintro ⟨B,rfl⟩
    exact ⟨Family.ofFrontier B,Family.ofFrontier_answers B⟩

theorem Family.toFrontier_success (A : Family d) (h : Width d) (f : FunctionFamily d) :
    (A.toFrontier h).success f = A.success f := by
  funext n
  simp only [FrontierCircuit.Family.success,Family.success,A.toFrontier_answers h]

theorem Family.ofFrontier_success (B : FrontierCircuit.Family d) (f : FunctionFamily d) :
    (Family.ofFrontier B).success f = B.success f := by
  funext n
  simp only [FrontierCircuit.Family.success,Family.success,Family.ofFrontier_answers B]

/--
Hardness for overlapping registers implies hardness for reserved fields
without any additional hypothesis on `d`.
-/
theorem Hard.frontier (h : Hard f) : FrontierCircuit.Hard f := by
  intro B
  rw [← Family.ofFrontier_success B]
  exact h _

theorem hard_iff (f : FunctionFamily d) (hd : Width d) :
    Hard f ↔ FrontierCircuit.Hard f := by
  refine ⟨Hard.frontier,?_⟩
  intro h A
  rw [← A.toFrontier_success hd]
  exact h _

/--
The complete one-wayness assumptions are equivalent for the same family
because the evaluator also determines its image width.
-/
theorem owf_iff (f : FunctionFamily d) : OWF f ↔ FrontierCircuit.OWF f :=
  ⟨fun h => ⟨h.1,h.2.frontier⟩,
   fun h => ⟨h.1,(hard_iff f (Evaluated.width h.1)).mpr h.2⟩⟩

/--
Given an exact evaluator, hardness for total unary-uniform circuits is
equivalent to machine one-wayness at the same `f` and `d`.
-/
theorem exact_iff (h : Evaluated f) :
    Hard f ↔ IsPostQuantumOWF (FairTapeMachine.original backend d) f :=
  (hard_iff f h.width).trans (FrontierCircuit.exact_iff h)

theorem OWF.secure (h : OWF f) :
    IsPostQuantumOWF (FairTapeMachine.original backend d) f :=
  (exact_iff h.1).mp h.2

/--
Existence is equivalent in the machine and circuit models. The two
existential witnesses may use different output representations.
-/
theorem existence_iff :
    (∃ (w : ℕ → ℕ) (g : FunctionFamily w),
      IsPostQuantumOWF (FairTapeMachine.original backend w) g) ↔
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w), OWF g := by
  rw [FrontierCircuit.existence_iff]
  exact exists_congr fun _ => exists_congr fun g => (owf_iff g).symm

end OwfCommit.CanonicalCircuit
