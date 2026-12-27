import OwfCommit.Model.PostQuantumOWF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite real averages and event indicators for the target-hash reduction. -/
namespace OwfCommit.TargetReductionMean

open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 500000

variable {X Y Z : Type} [Fintype X] [Fintype Y]

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_yes {P : Prop} (p : P) : mark P = 1 := by simp [mark,p]
theorem mark_no {P : Prop} (p : ¬P) : mark P = 0 := by simp [mark,p]
theorem mark_pos (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num
theorem mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num
theorem mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases p : P
  · rw [mark_yes p,mark_yes (h p)]
  · rw [mark_no p]; exact mark_pos Q
theorem mark_mul (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases p : P <;> simp [mark,p]
theorem mark_neg (P : Prop) : mark (¬P) = 1 - mark P := by
  by_cases h : P <;> simp [mark,h]
theorem mark_congr {P Q : Prop} (h : P ↔ Q) : mark P = mark Q := congrArg mark (propext h)
theorem mark_union {P : Prop} {Q : X → Prop} (h : P → ∃ i, Q i) :
    mark P ≤ ∑ i, mark (Q i) := by
  by_cases p : P
  · obtain ⟨i,hi⟩ := h p
    apply le_trans _ (Finset.single_le_sum (f := fun j => mark (Q j))
      (fun j _ => mark_pos _) (Finset.mem_univ i))
    rw [mark_yes p,mark_yes hi]
  · rw [mark_no p]; exact Finset.sum_nonneg (fun _ _ => mark_pos _)

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)
theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)
theorem avg_pos {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)
@[simp] theorem avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)
theorem avg_upper [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : avg f ≤ c :=
  (avg_mono h).trans_eq (avg_const c)
theorem avg_lower [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ avg f :=
  (avg_const c).symm.trans_le (avg_mono h)
theorem avg_add (f g : X → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg,Finset.sum_add_distrib,add_div]; rfl
theorem avg_sub (f g : X → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  rw [avg,Finset.sum_sub_distrib,sub_div]; rfl
theorem avg_scale (c : ℝ) (f : X → ℝ) : avg (fun i => c * f i) = c * avg f := by
  rw [avg,← Finset.mul_sum,mul_div_assoc]; rfl
theorem avg_mul (f : X → ℝ) (c : ℝ) : avg (fun i => f i * c) = avg f * c := by
  simp only [avg,← Finset.sum_mul]; ring
theorem avg_div (f : X → ℝ) (c : ℝ) : avg (fun i => f i / c) = avg f / c := by
  simp only [div_eq_mul_inv,avg_mul]
theorem avg_sum (f : X → Y → ℝ) : avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  simp only [avg,← Finset.sum_div]; rw [Finset.sum_comm]
theorem avg_comm (f : X → Y → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg fun i => f i j) := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm]; ring
theorem avg_equiv (e : X ≃ Y) (f : Y → ℝ) : avg (fun i => f (e i)) = avg f := by
  rw [avg,e.sum_comp, Fintype.card_congr e]; rfl
theorem avg_pair (f : X × Y → ℝ) : avg f = avg (fun x => avg fun y => f (x,y)) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]; ring
theorem avg_pi [DecidableEq X] (f : X → Y → ℝ) :
    avg (fun p : X → Y => ∏ i, f i (p i)) = ∏ i, avg (f i) := by
  simp only [avg,← Fintype.prod_sum, Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fun,Nat.cast_pow]
theorem avg_single (a : X) (f : X → ℝ) :
    avg (fun i => mark (i = a) * f i) = f a / Fintype.card X := by simp [avg,mark]
theorem avg_eq (a : X) : avg (fun i => mark (i = a)) = 1 / Fintype.card X := by
  simpa using avg_single a (fun _ => 1)

def count (P : X → Prop) : ℝ := ∑ i, mark (P i)
theorem count_pos {P : X → Prop} {x : X} (p : P x) : 1 ≤ count P := by
  rw [← mark_yes p]
  exact Finset.single_le_sum (f := fun i => mark (P i)) (fun _ _ => mark_pos _) (Finset.mem_univ x)
theorem count_upper (P : X → Prop) : count P ≤ Fintype.card X := by
  simpa [count] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => mark_le (P i))
theorem count_mono {P Q : X → Prop} (h : ∀ i, P i → Q i) : count P ≤ count Q :=
  Finset.sum_le_sum fun i _ => mark_mono (h i)
theorem mark_all (P : X → Prop) : mark (∀ i, P i) = ∏ i, mark (P i) := by
  by_cases h : ∀ i, P i
  · simp [mark_yes h, fun i => mark_yes (h i)]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [mark_no h,Finset.prod_eq_zero (Finset.mem_univ i) (mark_no hi)]
theorem count_pi [DecidableEq X] (P : X → Y → Prop) :
    count (fun p : X → Y => ∀ i, P i (p i)) = ∏ i, count (P i) := by
  simp only [count,mark_all]
  exact (Fintype.prod_sum (fun i j => mark (P i j))).symm

theorem uniform_real [Nonempty X] (K : X → PMF Z) (z : Z) :
    (((PMF.uniformOfFintype X).bind K) z).toReal = avg (fun x => (K x z).toReal) := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top
    ((PMF.uniformOfFintype X).apply_ne_top x) ((K x).apply_ne_top _))]
  simp only [avg,PMF.uniformOfFintype_apply,ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast,← Finset.mul_sum,div_eq_mul_inv,mul_comm]

end
end OwfCommit.TargetReductionMean
