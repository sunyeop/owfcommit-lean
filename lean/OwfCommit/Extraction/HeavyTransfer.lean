import OwfCommit.Model.PostQuantumOWF
import Mathlib.Tactic

/-!
# Changing the measure on heavy image values

On heavy values the image probability controls the weight of a uniform tag. Averaging this
comparison over the same public contexts and seeds relates the mass of heavy openings to
inversion success.
-/
namespace OwfCommit

noncomputable section
open scoped Classical

/-- Public choices, including any prefix, are drawn without the inversion challenge.
    The extractor returns a publicly verified preimage field, or failure. -/
structure HeavyTransfer {n d : ℕ} (f : Bits n → Bits d) (Λ : ℝ) where
  contexts : ℕ
  contextLaw : PMF (Fin contexts)
  seedWidth : Fin contexts → ℕ
  t : Fin contexts → ℕ
  delta₁ : Fin contexts → ℕ
  delta₃ : Fin contexts → ℕ
  budget : ∀ i, (2 : ℝ) ^ (delta₁ i + delta₃ i) ≤ Λ
  label : (i : Fin contexts) → Bits (seedWidth i) → Bits d → Bits (t i - delta₁ i)
  extract : (i : Fin contexts) → Bits (seedWidth i) → Bits (t i - delta₁ i) → PMF (Option (Bits n))

namespace HeavyTransfer

variable {n d : ℕ} {f : Bits n → Bits d} {Λ : ℝ}

/-- Probability of an actual uniform-input challenge taking the value y. -/
def imageMass (f : Bits n → Bits d) (y : Bits d) : ℝ :=
  (((PMF.uniformOfFintype (Bits n)).map f) y).toReal

theorem uniform_bit_mass {w : ℕ} (a : Bits w) :
    ((PMF.uniformOfFintype (Bits w)) a).toReal = 1 / (2 : ℝ)^w := by
  simp [PMF.uniformOfFintype_apply, Bits, one_div]

theorem imageMass_eq_fiber (f : Bits n → Bits d) (y : Bits d) :
    imageMass f y = ((Finset.univ.filter fun x => f x = y).card : ℝ) / (2 : ℝ)^n := by
  classical
  rw [imageMass, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, uniform_bit_mass, eq_comm (a := y)]
    rw [← Finset.sum_filter]
    simp [div_eq_mul_inv]
  · intro x _
    split_ifs <;> simp

abbrev Tag (T : HeavyTransfer f Λ) (i : Fin T.contexts) := Bits (T.t i - T.delta₁ i)
abbrev Seed (T : HeavyTransfer f Λ) (i : Fin T.contexts) := Bits (T.seedWidth i)

/-- The manuscript's pointwise public threshold for heavy image values. -/
def Heavy (T : HeavyTransfer f Λ) (i : Fin T.contexts) (y : Bits d) : Prop :=
  1 / (2 : ℝ)^(T.t i + T.delta₃ i) ≤ imageMass f y

theorem heavy_density (T : HeavyTransfer f Λ) (i : Fin T.contexts) {y : Bits d} (hy : T.Heavy i y) :
    1 / (2 : ℝ)^(T.t i - T.delta₁ i) ≤ Λ * imageMass f y := by
  have he : T.t i + T.delta₃ i ≤ T.t i - T.delta₁ i + (T.delta₁ i + T.delta₃ i) := by omega
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
  rw [pow_add 2 (T.t i - T.delta₁ i) (T.delta₁ i + T.delta₃ i)] at hp
  calc
    _ ≤ (2 : ℝ)^(T.delta₁ i + T.delta₃ i) / 2^(T.t i + T.delta₃ i) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa [mul_comm] using hp)
    _ = 2^(T.delta₁ i + T.delta₃ i) * (1 / 2^(T.t i + T.delta₃ i)) := by ring
    _ ≤ _ := mul_le_mul (T.budget i) hy (by positivity)
      ((show (0 : ℝ) ≤ 2^(T.delta₁ i + T.delta₃ i) by positivity).trans (T.budget i))

/-- Summing over designated inputs marginalizes all auxiliary opening fields. -/
def returnedFiber (T : HeavyTransfer f Λ) (i : Fin T.contexts) (s : T.Seed i)
    (a : T.Tag i) (y : Bits d) : ℝ :=
  ∑ x, if f x = y then (T.extract i s a (some x)).toReal else 0

theorem returnedFiber_nonneg (T : HeavyTransfer f Λ) (i : Fin T.contexts) (s : T.Seed i)
    (a : T.Tag i) (y : Bits d) : 0 ≤ T.returnedFiber i s a y := by
  unfold returnedFiber
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> positivity

/-- The uniform experiment checks that the returned opening actually opens its external tag. -/
def uniformGiven (T : HeavyTransfer f Λ) (i : Fin T.contexts) (s : T.Seed i) : ℝ := by
  classical
  exact ∑ a : T.Tag i, ((PMF.uniformOfFintype (T.Tag i)) a).toReal *
    ∑ y, if T.Heavy i y ∧ T.label i s y = a then T.returnedFiber i s a y else 0

/-- In the inversion experiment the target tag is computed from the actual challenge;
    every valid preimage of that challenge is a success. -/
def challengeGiven (T : HeavyTransfer f Λ) (i : Fin T.contexts) (s : T.Seed i) : ℝ :=
  ∑ y, imageMass f y * T.returnedFiber i s (T.label i s y) y

def publicAverage (T : HeavyTransfer f Λ) (p : (i : Fin T.contexts) → T.Seed i → ℝ) : ℝ :=
  ∑ i, ∑ s : T.Seed i, (T.contextLaw i).toReal *
    ((PMF.uniformOfFintype (T.Seed i)) s).toReal * p i s

def uniformHeavyMass (T : HeavyTransfer f Λ) : ℝ := T.publicAverage T.uniformGiven
def challengeSuccess (T : HeavyTransfer f Λ) : ℝ := T.publicAverage T.challengeGiven

theorem uniformGiven_eq (T : HeavyTransfer f Λ) (i : Fin T.contexts) (s : T.Seed i) :
    T.uniformGiven i s = (1 / (2 : ℝ)^(T.t i - T.delta₁ i)) *
      ∑ y, if T.Heavy i y then T.returnedFiber i s (T.label i s y) y else 0 := by
  classical
  simp only [uniformGiven, uniform_bit_mass, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : T.Heavy i y <;> simp [hy]

private theorem conditional_bound (T : HeavyTransfer f Λ) (i : Fin T.contexts) (s : T.Seed i) :
    T.uniformGiven i s ≤ Λ * T.challengeGiven i s := by
  classical
  rw [T.uniformGiven_eq, challengeGiven, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : T.Heavy i y
  · simp only [hy, ite_true]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (T.heavy_density i hy) (T.returnedFiber_nonneg ..)
  · simp only [hy, ite_false, mul_zero]
    have hΛ := (show (0 : ℝ) ≤ 2^(T.delta₁ i + T.delta₃ i) by positivity).trans (T.budget i)
    exact mul_nonneg hΛ (mul_nonneg ENNReal.toReal_nonneg (T.returnedFiber_nonneg ..))

/-- Transfer from the uniform label experiment to inversion, averaged over the same
    public context and an independent uniform seed in each experiment. -/
theorem change_of_measure (T : HeavyTransfer f Λ) (hΛ : 0 < Λ) :
    T.uniformHeavyMass / Λ ≤ T.challengeSuccess := by
  apply (div_le_iff₀ hΛ).mpr
  simp only [uniformHeavyMass, challengeSuccess, publicAverage, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro s _
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (T.conditional_bound i s)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = _ := by ring

/-- The inverter uses the challenge only in its call to the conditional extractor. -/
def inverterLaw (T : HeavyTransfer f Λ) (y : Bits d) : PMF (Option (Bits n)) :=
  T.contextLaw.bind fun i => (PMF.uniformOfFintype (T.Seed i)).bind fun s =>
    T.extract i s (T.label i s y)

private def isPreimage (f : Bits n → Bits d) (y : Bits d) : Option (Bits n) → Bool
  | none => false
  | some x => decide (f x = y)

private theorem bind_toReal {α β : Type*} [Fintype α] (p : PMF α) (k : α → PMF β) (b : β) :
    ((p.bind k) b).toReal = ∑ a, (p a).toReal * ((k a) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · exact fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((k a).apply_ne_top b)

private theorem preimage_toReal (p : PMF (Option (Bits n))) (y : Bits d) :
    ((p.map (isPreimage f y)) true).toReal =
      ∑ x, if f x = y then (p (some x)).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [Fintype.sum_option]
    simp [isPreimage, apply_ite ENNReal.toReal]
  · intro a _
    split_ifs
    · exact p.apply_ne_top a
    · simp

/-- This is the same uniform-preimage success experiment as in `inversionProbability`,
    at a fixed input length with the above conditional output law. -/
theorem challengeSuccess_eq_game (T : HeavyTransfer f Λ) :
    T.challengeSuccess = (((PMF.uniformOfFintype (Bits n)).bind fun x =>
      (T.inverterLaw (f x)).map fun
        | none => false
        | some x' => decide (f x' = f x)) true).toReal := by
  let Y := (PMF.uniformOfFintype (Bits n)).map f
  let test := fun i (s : T.Seed i) y =>
    (T.extract i s (T.label i s y)).map (isPreimage f y)
  have game :
      ((PMF.uniformOfFintype (Bits n)).bind fun x =>
        (T.inverterLaw (f x)).map (isPreimage f (f x))) =
      T.contextLaw.bind fun i => (PMF.uniformOfFintype (T.Seed i)).bind fun s =>
        Y.bind (test i s) := by
    calc
      _ = Y.bind (fun y => (T.inverterLaw y).map (isPreimage f y)) := (PMF.bind_map ..).symm
      _ = T.contextLaw.bind (fun i => Y.bind fun y =>
            (PMF.uniformOfFintype (T.Seed i)).bind fun s => test i s y) := by
          simp only [inverterLaw, PMF.map_bind, test]
          apply PMF.bind_comm
      _ = _ := by
        congr 1
        funext i
        apply PMF.bind_comm
  change T.challengeSuccess = (((PMF.uniformOfFintype (Bits n)).bind fun x =>
    (T.inverterLaw (f x)).map (isPreimage f (f x))) true).toReal
  rw [game]
  simp only [challengeSuccess, publicAverage, challengeGiven, imageMass, Y, test,
    bind_toReal, preimage_toReal, returnedFiber, Finset.mul_sum, mul_assoc]

/-- An implementation realizing the conditional law has exactly this inversion probability. -/
theorem challengeSuccess_eq_inversionProbability {length : ℕ → ℕ} {family : FunctionFamily length}
    (T : HeavyTransfer (family n) Λ) (run : InverterLaw length) (h : run n = T.inverterLaw) :
    T.challengeSuccess = (inversionProbability family run n).toReal := by
  rw [inversionProbability, h]
  exact T.challengeSuccess_eq_game

end HeavyTransfer
end
end OwfCommit
