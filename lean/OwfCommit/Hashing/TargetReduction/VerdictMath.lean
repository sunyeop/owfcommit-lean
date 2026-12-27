import OwfCommit.Recording.HeavySources.InstalledEstimate

/-! Exact integer tests for the local estimator's tolerance. An absent outcome has the midpoint score. -/
namespace OwfCommit.TargetReductionVerdictMath

open HeavyInstalledEstimate (rawValue)
open PublicRepairSchedule (η)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

abbrev Bin (p : ℕ) := Fin (2*(p+1)+1)

def score (p : ℕ) : Option (Bin p) → ℕ
  | none => p+1
  | some z => z.val

theorem normalized (p : ℕ) (z : Option (Bin p)) :
    rawValue p z = score p z / (2*((p:ℝ)+1)) := by
  cases z with
  | none =>
    simp only [rawValue,HeavySourceEstimate.value,score,Nat.cast_add,Nat.cast_one]
    have hd : 0 < (p:ℝ)+1 := by positivity
    field_simp
    ring
  | some k =>
    simp only [rawValue,HeavySourceEstimate.value,score,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,Nat.cast_ofNat]
    ring

theorem integer_test (p f a b : ℕ) :
    |(a:ℝ)/(2*((p:ℝ)+1)) - (b:ℝ)/(2*((p:ℝ)+1))| ≤ η f/2 ↔
      (if f = 0 then a = b else a*f ≤ b*f + (p+1) ∧ b*f ≤ a*f + (p+1)) := by
  have hd : 0 < 2*((p:ℝ)+1) := by positivity
  by_cases hz : f = 0
  · rw [ite_eq_left hz, hz, η]
    simp [sub_eq_zero,div_left_inj' hd.ne']
  rw [ite_eq_right hz]
  have hf : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hη : η f / 2 = 1 / ((f:ℝ)*2) := by unfold η; field_simp
  rw [← sub_div,abs_div,abs_of_pos hd,hη,div_le_div_iff₀ hd (by positivity),
    ← mul_assoc,one_mul]
  have e : |(a:ℝ)-b| * (f:ℝ) = |(a:ℝ)*f-(b:ℝ)*f| := by
    rw [← sub_mul,abs_mul,abs_of_pos hf]
  have z : (a*f ≤ b*f + (p+1) ∧ b*f ≤ a*f + (p+1)) ↔
      ((a:ℝ)*f ≤ (b:ℝ)*f + ((p:ℝ)+1) ∧ (b:ℝ)*f ≤ (a:ℝ)*f + ((p:ℝ)+1)) := by
    norm_cast
  rw [e,z]
  have cancel (t v : ℝ) : t*2 ≤ 2*v ↔ t ≤ v := by constructor <;> intro h <;> linarith
  rw [cancel,abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem criterion (p f : ℕ) (x y : Option (Bin p)) :
    |rawValue p x - rawValue p y| ≤ η f/2 ↔
      (if f = 0 then score p x = score p y else
        score p x * f ≤ score p y * f + (p+1) ∧
        score p y * f ≤ score p x * f + (p+1)) := by
  rw [normalized,normalized,integer_test]

end
end OwfCommit.TargetReductionVerdictMath
