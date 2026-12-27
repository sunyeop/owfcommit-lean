import OwfCommit.Hashing.TargetReduction.Threshold

/-! Under the same pair of public guesses, both exceptional sets have exponentially small mass. The two products count actual sets of preimages. -/
namespace OwfCommit.TargetReductionProduct

open TargetReductionMean TargetReductionLinear TargetReductionBucket TargetReductionGap TargetReductionConcentration TargetReductionThreshold Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v r n B T : ℕ}

abbrev Blocks (v T : ℕ) := Fin T → Bits v
abbrev Keys (v r T : ℕ) := Fin T → MatrixKey v r

def merge : Keys v r T × Blocks v T ≃ (Fin T → Sample v r) where
  toFun p i := (p.1 i,p.2 i)
  invFun w := (fun i => (w i).1,fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_blocks (f : (Fin T → Sample v r) → ℝ) :
    avg (fun M : Keys v r T => avg (fun x : Blocks v T => f (fun i => (M i,x i)))) = avg f := by
  rw [← avg_equiv merge f,avg_pair]
  rfl

theorem dev {f : Sample v r → ℝ} (h : within v f) (w : Sample v r) :
    |log (f w) - entropy f| ≤ (v:ℝ)+1 := by
  have b := log_range h w
  have m := mean_range h
  have uv := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) v) two_upper
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem upper {f : Sample v r → ℝ} (h : within v f)
    (le : copies v n * entropy f + margin v n + n * log 2 ≤ B * log 2) :
    avg (fun w : Fin (copies v n) → Sample v r =>
      mark ((2:ℝ)^B < (∏ i, f (w i)) * 2^n)) ≤ rate n := by
  let s := fun w => log (f w) - entropy f
  have zero : avg s = 0 := by
    unfold s entropy
    rw [avg_sub,avg_const,sub_self]
  apply le_trans _ (small_tail v n (dev h) zero)
  apply avg_mono
  intro w
  apply mark_mono
  intro large
  have e := Real.log_le_log (show (0:ℝ) < 2^B by positivity) large.le
  have pos (i) : 0 < f (w i) := zero_lt_one.trans_le (h (w i)).1
  rw [log_mul (Finset.prod_pos (fun i _ => pos i)).ne' (by positivity),
    log_prod (fun i _ => (pos i).ne'),log_pow,log_pow] at e
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem lower {f : Sample v r → ℝ} (h : within v f)
    (le : (B+n : ℝ)*log 2 + margin v n ≤ copies v n * entropy f) :
    avg (fun w : Fin (copies v n) → Sample v r =>
      mark ((∏ i, f (w i)) < (2:ℝ)^(B+n))) ≤ rate n := by
  let s := fun w => entropy f - log (f w)
  have zero : avg s = 0 := by
    unfold s entropy
    rw [avg_sub,avg_const,sub_self]
  have bd (w) : |s w| ≤ (v:ℝ)+1 := by unfold s; rw [abs_sub_comm]; exact dev h w
  apply le_trans _ (small_tail v n bd zero)
  apply avg_mono
  intro w
  apply mark_mono
  intro small
  have pos (i) : 0 < f (w i) := zero_lt_one.trans_le (h (w i)).1
  have e := Real.log_le_log (Finset.prod_pos (fun i _ => pos i)) small.le
  rw [log_prod (fun i _ => (pos i).ne'),log_pow,Nat.cast_add] at e
  unfold s
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

variable (g : Bits v → Bits v)

def digest (M : Keys v r T) (x : Blocks v T) : Blocks r T := fun i => hash g (M i) (x i)

def Accessible (M : Keys v r T) (x z : Blocks v T) : Prop :=
  ∀ i, Easy g (M i) (x i) (z i)

theorem fibers (M : Keys v r T) (x : Blocks v T) :
    count (fun z => digest g M z = digest g M x) = ∏ i, total g (M i,x i) := by
  have same : (fun z => digest g M z = digest g M x) =
      (fun z => ∀ i, hash g (M i) (x i) = hash g (M i) (z i)) := by
    funext z
    apply propext
    rw [eq_comm,funext_iff]; rfl
  rw [same]
  exact count_pi (fun i y => hash g (M i) (x i) = hash g (M i) y)

theorem accessible_count (M : Keys v r T) (x : Blocks v T) :
    count (Accessible g M x) = ∏ i, easy g (M i,x i) :=
  count_pi (fun i y => Easy g (M i) (x i) y)

theorem accessible_tail (sep : Separated g n r B) :
    avg (fun M : Keys v r (copies v n) => avg fun x =>
      mark ((2:ℝ)^B < count (Accessible g M x) * 2^n)) ≤ rate n := by
  simp only [accessible_count]
  rw [avg_blocks (fun w : Fin (copies v n) → Sample v r =>
    mark ((2:ℝ)^B < (∏ i, easy g (w i)) * 2^n))]
  exact upper (easy_in g r) sep.1

theorem fiber_tail (sep : Separated g n r B) :
    avg (fun M : Keys v r (copies v n) => avg fun x =>
      mark (count (fun z => digest g M z = digest g M x) < (2:ℝ)^(B+n))) ≤ rate n := by
  simp only [fibers]
  rw [avg_blocks (fun w : Fin (copies v n) → Sample v r =>
    mark ((∏ i, total g (w i)) < (2:ℝ)^(B+n)))]
  exact lower (total_in g r) sep.2

end
end OwfCommit.TargetReductionProduct
