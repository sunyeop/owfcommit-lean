import OwfCommit.Recording.RecordingCoverage
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Extend a sampled classical history by witnesses drawn after the run.
These draws recover the desired marginal at each slot without changing any
operation on the state passed to a later slot. -/
namespace OwfCommit.WitnessDecoration

noncomputable section
open scoped Classical
open RecordingCoverage
variable {Ω X : Type} {W : ℕ} [Fintype X]

def weight (p : Ω → ℝ) (q : Ω → Fin W → X → ℝ) (z : Ω × (Fin W → X)) : ℝ :=
  p z.1 * ∏ i, q z.1 i (z.2 i)

theorem coarse (p : Ω → ℝ) (q : Ω → Fin W → X → ℝ)
    (hq : ∀ ω j, ∑ x, q ω j x = 1) (ω : Ω) :
    ∑ a : Fin W → X, weight p q (ω,a) = p ω := by
  simp only [weight, ← Finset.mul_sum, ← Fintype.prod_sum, hq, Finset.prod_const_one, mul_one]

private theorem one_slot (q : Fin W → X → ℝ) (hq : ∀ i, ∑ x, q i x = 1)
    (j : Fin W) (g : X → ℝ) :
    ∑ a : Fin W → X, (∏ i, q i (a i)) * g (a j) = ∑ x, q j x * g x := by
  let t (i : Fin W) (x : X) := if i = j then g x else 1
  have row (i : Fin W) : (∑ x, q i x * t i x) = if i = j then ∑ x, q j x * g x else 1 := by
    by_cases h : i = j
    · subst i; simp [t]
    · simp [t,h,hq]
  calc
    _ = ∑ a : Fin W → X, ∏ i, (q i (a i) * t i (a i)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_mul_distrib]
      simp [t]
    _ = ∏ i, ∑ x, q i x * t i x :=
      (Fintype.prod_sum (κ := fun _ : Fin W => X) (fun i x => q i x * t i x)).symm
    _ = _ := by simp_rw [row]; simp

theorem slot_mean [Fintype Ω] (p : Ω → ℝ) (q : Ω → Fin W → X → ℝ)
    (hq : ∀ ω j, ∑ x, q ω j x = 1) (j : Fin W) (test : Ω → X → ℝ) :
    (∑ z, weight p q z * test z.1 (z.2 j)) = ∑ ω, p ω * ∑ x, q ω j x * test ω x := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [weight,mul_assoc,← Finset.mul_sum,one_slot _ (hq ω)]

theorem stopped [Fintype Ω] (p : Ω → ℝ) (q : Ω → Fin W → X → ℝ)
    (hq : ∀ ω j, ∑ x, q ω j x = 1) (event : Ω → Fin W → X → Prop) :
    uniformStopMass (weight p q) (fun z j => event z.1 j (z.2 j)) =
      (∑ j, ∑ ω, p ω * ∑ x, if event ω j x then q ω j x else 0) / (W : ℝ) := by
  unfold uniformStopMass
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simpa [mul_ite] using slot_mean p q hq j (fun ω x => if event ω j x then 1 else 0)

end
end OwfCommit.WitnessDecoration
