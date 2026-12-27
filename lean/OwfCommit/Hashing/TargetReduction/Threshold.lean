import OwfCommit.Hashing.TargetReduction.Gap
import OwfCommit.Hashing.TargetReduction.Concentration

/-! The width and threshold that separate the two products of fiber sizes are used only to analyze a public list of guesses. -/
namespace OwfCommit.TargetReductionThreshold

open TargetReductionMean TargetReductionLinear TargetReductionBucket TargetReductionGap TargetReductionConcentration Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v r n : ℕ} (g : Bits v → Bits v)

def width (v n : ℕ) : ℕ := copies v n * v

def within {X : Type} (v : ℕ) (f : X → ℝ) := ∀ x, 1 ≤ f x ∧ f x ≤ 2^v

theorem easy_in (r : ℕ) : within v (easy g (r := r)) := by
  intro w
  have b := bounds g w
  exact ⟨b.1,b.2.1.trans b.2.2⟩

theorem total_in (r : ℕ) : within v (total g (r := r)) := by
  intro w
  have b := bounds g w
  exact ⟨b.1.trans b.2.1,b.2.2⟩

theorem two_upper : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem two_pos : 0 < log 2 := Real.log_pos (by norm_num)

theorem log_range {X : Type} {f : X → ℝ} (h : within v f) (w : X) :
    0 ≤ log (f w) ∧ log (f w) ≤ v * log 2 := by
  refine ⟨log_nonneg (h w).1,?_⟩
  rw [← log_pow]
  exact log_le_log (zero_lt_one.trans_le (h w).1) (h w).2

theorem mean_range {f : Sample v r → ℝ} (h : within v f) :
    0 ≤ entropy f ∧ entropy f ≤ v * log 2 :=
  ⟨avg_pos fun w => (log_range h w).1,avg_upper fun w => (log_range h w).2⟩

theorem six_margins (v n : ℕ) :
    6 * margin v n ≤ copies v n * (1/(20*(v+1 : ℝ))) := by
  unfold copies margin
  push_cast
  have hv : (0:ℝ) < v+1 := by positivity
  field_simp
  nlinarith [show (0:ℝ) ≤ ((v:ℝ)+1)^4*n by positivity]

def Separated (n r B : ℕ) : Prop :=
  copies v n * entropy (r := r) (easy g) + margin v n + n * log 2 ≤ B * log 2 ∧
  (B+n : ℝ) * log 2 + margin v n ≤ copies v n * entropy (r := r) (total g)

theorem choose_threshold (h : Thin g) (hn : 1 ≤ n) :
    ∃ (i : Fin (v+1)) (B : Fin (width v n)), Separated g n i.val B.val := by
  obtain ⟨i,good⟩ := some_width g h
  let T : ℝ := copies v n
  let e := T * entropy (r := i.val) (easy g)
  let a := T * entropy (r := i.val) (total g)
  let m := margin v n
  have lo : 0 ≤ e := mul_nonneg (Nat.cast_nonneg _) (mean_range (easy_in g i.val)).1
  have hi : a ≤ width v n * log 2 := by
    rw [width,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mean_range (total_in g i.val)).2 (Nat.cast_nonneg _)
  have delta : 6 * m ≤ a - e := by
    apply (six_margins v n).trans
    unfold a e T
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left good (Nat.cast_nonneg _)
  have hm : (n : ℝ) ≤ m := margin_le v n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ln : n * log 2 ≤ (n:ℝ) := mul_le_of_le_one_right (by positivity) two_upper
  have lp := two_pos
  let B := ⌈(e+m)/log 2⌉₊ + n
  have low : e+m+n*log 2 ≤ B*log 2 := by
    unfold B
    rw [Nat.cast_add,add_mul]
    exact add_le_add_left ((div_le_iff₀ lp).mp (Nat.le_ceil _)) _
  have high : ((B:ℝ)+n)*log 2 + m ≤ a := by
    have c := Nat.ceil_lt_add_one (show 0 ≤ (e+m)/log 2 from div_nonneg (by linarith) lp.le)
    have ceil := mul_lt_mul_of_pos_right c lp
    rw [add_mul,div_mul_cancel₀ _ lp.ne',one_mul] at ceil
    unfold B
    rw [Nat.cast_add]
    linarith [two_upper]
  have fit : B < width v n := by
    have lt : (B:ℝ) * log 2 < width v n * log 2 := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) lp.le]
    exact_mod_cast lt_of_mul_lt_mul_right lt lp.le
  exact ⟨i,⟨B,fit⟩,low,high⟩

end
end OwfCommit.TargetReductionThreshold
