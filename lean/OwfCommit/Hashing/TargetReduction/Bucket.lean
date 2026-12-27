import OwfCommit.Hashing.TargetReduction.Linear

/-! Group output masses by a dyadic threshold. A selected pair contributes at least a fifth to the reciprocal-fiber average at the appropriate width. -/
namespace OwfCommit.TargetReductionBucket

open TargetReductionMean TargetReductionLinear
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v r : ℕ}

def freq {X Y : Type} [Fintype X] (g : X → Y) (x : X) :=
  avg fun z => mark (g x = g z)

theorem freq_pos {X Y : Type} [Fintype X] (g : X → Y) (x : X) : 0 < freq g x := by
  let _ : Nonempty X := ⟨x⟩
  apply div_pos _ (by positivity)
  exact lt_of_lt_of_le zero_lt_one (count_pos (x := x) (P := fun z => g x = g z) rfl)

theorem freq_upper {X Y : Type} [Fintype X] (g : X → Y) (x : X) : freq g x ≤ 1 := by
  let _ : Nonempty X := ⟨x⟩
  exact avg_upper fun _ => mark_le _

variable (g : Bits v → Bits v)

def Thin : Prop := ∀ x, freq g x ≤ 1/2

def hash (M : MatrixKey v r) (x : Bits v) : Bits r := linear M (g x)

def Hard (r : ℕ) (x z : Bits v) : Prop := g x ≠ g z ∧ rate r ≤ freq g z

def Selected (x z : Bits v) : Prop := g x ≠ g z ∧ freq g x ≤ freq g z

theorem dyadic (y : Bits v) :
    ∃ i : Fin (v+1), rate i.val ≤ freq g y ∧ freq g y ≤ 2 * rate i.val := by
  have l : rate v ≤ freq g y := by
    have h := count_pos (x := y) (P := fun z => g y = g z) rfl
    simp only [rate, freq, avg, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right h (by positivity)
  have e : ∃ k, rate k ≤ freq g y := ⟨v,l⟩
  let k := Nat.find e
  have hk : k ≤ v := Nat.find_min' e l
  refine ⟨⟨k,by omega⟩,Nat.find_spec e,?_⟩
  change freq g y ≤ 2 * rate k
  by_cases z : k = 0
  · rw [z]
    exact (freq_upper g y).trans (by norm_num [rate])
  · have hi : k-1 < Nat.find e := by change k-1 < k; omega
    have h : freq g y < rate (k-1) := lt_of_not_ge (Nat.find_min e hi)
    apply h.le.trans_eq
    have eq : (2 : ℝ)^k = 2^(k-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    unfold rate
    rw [eq]
    field_simp

theorem pair_mass (h : Thin g) :
    (1:ℝ)/4 ≤ avg (fun x => avg fun y => mark (Selected g x y)) := by
  have bound (x : Bits v) :
      (1:ℝ)/2 ≤ avg (fun y => mark (Selected g x y) + mark (Selected g y x)) := by
    calc
      _ ≤ 1 - freq g x := by linarith [h x]
      _ = avg (fun y => 1 - mark (g x = g y)) := by rw [avg_sub,avg_const]; rfl
      _ ≤ _ := by
        apply avg_mono
        intro y
        rw [← mark_neg]
        by_cases p : g x = g y
        · rw [mark_no (not_not.mpr p)]
          exact add_nonneg (mark_pos _) (mark_pos _)
        · rcases le_total (freq g x) (freq g y) with le | le
          · exact le_add_of_le_of_nonneg (mark_mono fun _ => ⟨p,le⟩) (mark_pos _)
          · exact le_add_of_nonneg_of_le (mark_pos _) (mark_mono fun _ => ⟨Ne.symm p,le⟩)
  have a := avg_lower bound
  simp only [avg_add] at a
  rw [avg_comm (fun x y => mark (Selected g y x))] at a
  linarith

theorem moment {x y : Bits v} (d : g x ≠ g y) (r : ℕ) :
    avg (fun M : MatrixKey v r => mark (hash g M x = hash g M y) * freq (hash g M) x)
      ≤ rate r * (rate r + freq g x + freq g y) := by
  have ht := (rate_pos r).le
  unfold freq
  simp only [← avg_scale]
  rw [avg_comm]
  have law : rate r * (rate r + avg (fun z => mark (g x = g z)) + avg (fun z => mark (g y = g z))) =
      avg (fun z => rate r * (rate r + mark (g x = g z) + mark (g y = g z))) := by
    rw [avg_scale,avg_add,avg_add,avg_const]
  rw [law]
  apply avg_mono
  intro z
  have base : avg (fun M : MatrixKey v r => mark (hash g M x = hash g M y) *
      mark (hash g M x = hash g M z)) ≤ rate r := by
    rw [← collision d r]
    exact avg_mono fun _ => mul_le_of_le_one_right (mark_pos _) (mark_le _)
  by_cases e : g x = g z
  · apply base.trans
    rw [mark_yes e]
    have h := mark_pos (g y = g z)
    nlinarith [mul_nonneg ht h]
  by_cases f : g y = g z
  · apply base.trans
    rw [mark_no e,mark_yes f]
    nlinarith
  rw [mark_no e,mark_no f,add_zero,add_zero]
  exact (joint d e f r).le

theorem pair_gain {x y : Bits v} (d : Selected g x y) (r : ℕ)
    (good : rate r ≤ freq g y) (limit : freq g y ≤ 2 * rate r) :
    (1:ℝ)/5 ≤ avg (fun M : MatrixKey v r =>
      mark (hash g M x = hash g M y ∧ Hard g r x y) / freq (hash g M) x) := by
  let t := rate r
  let C := fun M : MatrixKey v r => mark (hash g M x = hash g M y)
  let q := fun M : MatrixKey v r => freq (hash g M) x
  have ht : 0 < t := rate_pos r
  have p : Hard g r x y := ⟨d.1,good⟩
  simp only [mark_mul,mark_yes p,mul_one]
  change (1:ℝ)/5 ≤ avg (fun M => C M / q M)
  have inequality (M : MatrixKey v r) :
      10*t*C M ≤ 25*t^2*(C M / q M) + C M*q M := by
    have hq : 0 < q M := freq_pos _ _
    have hC : 0 ≤ C M := mark_pos _
    field_simp
    nlinarith [mul_nonneg hC (sq_nonneg (5*t - q M))]
  have av := avg_mono inequality
  rw [avg_add,avg_scale,avg_scale,show avg C = t from collision d.1 r] at av
  have mm : avg (fun M => C M*q M) ≤ 5*t^2 := by
    apply (moment g d.1 r).trans
    change t*(t+freq g x+freq g y) ≤ _
    rw [show 5*t^2 = t*(5*t) by ring]
    exact mul_le_mul_of_nonneg_left (by dsimp [t]; linarith [d.2]) ht.le
  apply le_of_mul_le_mul_left _ (show 0 < 25*t^2 by positivity)
  linarith

end
end OwfCommit.TargetReductionBucket
