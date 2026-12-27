import OwfCommit.Hashing.TargetReduction.Bucket

/-! Average logarithmic separation between the whole fiber and the part left after removing the heavy, distinct outputs. No entropy advice is used to evaluate the hash. -/
namespace OwfCommit.TargetReductionGap

open TargetReductionMean TargetReductionLinear TargetReductionBucket
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v r : ℕ} (g : Bits v → Bits v)

abbrev Sample (v r : ℕ) := MatrixKey v r × Bits v

def Easy (M : MatrixKey v r) (x z : Bits v) : Prop :=
  hash g M x = hash g M z ∧ ¬ Hard g r x z

def total (w : Sample v r) : ℝ := count (fun z => hash g w.1 w.2 = hash g w.1 z)

def easy (w : Sample v r) : ℝ := count (Easy g w.1 w.2)

theorem easy_refl (M : MatrixKey v r) (x : Bits v) : Easy g M x x := ⟨rfl,fun p => p.1 rfl⟩

theorem bounds (w : Sample v r) : 1 ≤ easy g w ∧ easy g w ≤ total g w ∧ total g w ≤ 2^v :=
  ⟨count_pos (easy_refl g w.1 w.2),count_mono fun _ p => p.1,
    (count_upper _).trans_eq (by simp)⟩

def benefit (x y : Bits v) (i : Fin (v+1)) : ℝ :=
  avg (fun M : MatrixKey v i.val =>
    mark (hash g M x = hash g M y ∧ Hard g i.val x y) / freq (hash g M) x)

theorem aggregate (h : Thin g) :
    (1:ℝ)/20 ≤ ∑ i, avg (fun x => avg (fun y => benefit g x y i)) := by
  have step (x y : Bits v) : mark (Selected g x y) / 5 ≤ ∑ i, benefit g x y i := by
    have pos (i : Fin (v+1)) : 0 ≤ benefit g x y i :=
      avg_pos fun _ => div_nonneg (mark_pos _) (freq_pos _ _).le
    by_cases p : Selected g x y
    · obtain ⟨i,lo,hi⟩ := dyadic g y
      rw [mark_yes p]
      exact (pair_gain g p i.val lo hi).trans
        (Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ i))
    · rw [mark_no p,zero_div]
      exact Finset.sum_nonneg (fun i _ => pos i)
  have a := avg_mono (fun x => avg_mono (step x))
  simp only [avg_sum, avg_div] at a
  linarith [pair_mass g h]

theorem fraction (M : MatrixKey v r) (x : Bits v) :
    avg (fun y => mark (hash g M x = hash g M y ∧ Hard g r x y) / freq (hash g M) x) =
      1 - easy g (M,x) / total g (M,x) := by
  have ht : 0 < total g (M,x) := lt_of_lt_of_le zero_lt_one
    ((bounds g (M,x)).1.trans (bounds g (M,x)).2.1)
  have hc : 0 < (Fintype.card (Bits v) : ℝ) := by positivity
  have diff : ∑ y, mark (hash g M x = hash g M y ∧ Hard g r x y) =
      total g (M,x) - easy g (M,x) := by
    unfold total easy count
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    simp only [Easy,mark_mul,mark_neg]
    ring
  rw [avg_div,avg,diff]
  change _ / (total g (M,x) / Fintype.card (Bits v)) = _
  field_simp

theorem less (M : MatrixKey v r) (x : Bits v) :
    1 - easy g (M,x) / total g (M,x) ≤
      Real.log (total g (M,x)) - Real.log (easy g (M,x)) := by
  have b := bounds g (M,x)
  have e : 0 < easy g (M,x) := zero_lt_one.trans_le b.1
  have t : 0 < total g (M,x) := e.trans_le b.2.1
  have h := Real.log_le_sub_one_of_pos (div_pos e t)
  rw [Real.log_div e.ne' t.ne'] at h
  linarith

def entropy (w : Sample v r → ℝ) := avg fun x => Real.log (w x)

def gap (r : ℕ) := entropy (r := r) (total g) - entropy (r := r) (easy g)

theorem gain_le (i : Fin (v+1)) :
    avg (fun x => avg (fun y => benefit g x y i)) ≤ gap g i.val := by
  unfold gap entropy
  rw [← avg_sub,avg_pair]
  conv_rhs => rw [avg_comm]
  apply avg_mono
  intro x
  unfold benefit
  rw [avg_comm]
  apply avg_mono
  intro M
  rw [fraction]
  exact less g M x

theorem some_width (h : Thin g) :
    ∃ i : Fin (v+1), (1:ℝ)/(20*(v+1 : ℝ)) ≤ gap g i.val := by
  have s := (aggregate g h).trans (Finset.sum_le_sum (s := Finset.univ)
    fun i _ => gain_le g i)
  by_contra! bad
  have strict := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    Finset.univ_nonempty (fun i _ => bad i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at strict
  have eq : ((v:ℝ)+1) * (1/(20*(v+1 : ℝ))) = 1/20 := by field_simp
  exact (not_lt_of_ge s) (strict.trans_eq eq)

end
end OwfCommit.TargetReductionGap
