import OwfCommit.Arguments.Reduction.GridNPLayout

/-! Address arithmetic for coordinates that can influence the output. -/
namespace OwfCommit.GridNP

variable {α : Type} {k : ℕ} (e : α ≃ Fin (k+1))

private theorem quotient {i j n : ℕ} (h : j < n) : (i*n+j)/n = i := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt h,zero_add]

private theorem remainder {i j n : ℕ} (h : j < n) : (i*n+j)%n = j := by
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

private theorem before {i j n b : ℕ} (hi : i < b) (hj : j < n) :
    i*n+j < b*n := by
  have h := Nat.mul_le_mul_right n (show i+1 ≤ b from hi)
  rw [Nat.succ_mul] at h
  omega

variable (fuel t j : ℕ) (z : α)

theorem time_loc (hj : j ≤ fuel) : timeAt k fuel (loc e fuel t j z) = t := by
  unfold timeAt loc
  rw [quotient (e z).isLt,quotient (by omega : j < fuel+1)]

theorem column_loc (hj : j ≤ fuel) : columnAt k fuel (loc e fuel t j z) = j := by
  unfold columnAt loc
  rw [quotient (e z).isLt,remainder (by omega : j < fuel+1)]

theorem tag_loc : tag e (loc e fuel t j z) = z := by
  unfold tag loc
  apply e.injective
  rw [e.apply_symm_apply]
  exact Fin.ext (remainder (e z).isLt)

theorem within (ht : t ≤ fuel) (hj : j ≤ fuel) :
    loc e fuel t j z < gridSize k fuel :=
  before (before (Nat.lt_succ_of_le ht) (Nat.lt_succ_of_le hj)) (e z).isLt

theorem loc_before (m : ℕ) (u : α) (hm : m ≤ fuel) :
    loc e fuel t m u < loc e fuel (t+1) j z := by
  have hr : t*(fuel+1)+m < (t+1)*(fuel+1) := before (Nat.lt_succ_self t) (Nat.lt_succ_of_le hm)
  have row : t*(fuel+1)+m < (t+1)*(fuel+1)+j := by omega
  exact lt_of_lt_of_le (before row (e u).isLt) (Nat.le_add_right _ _)

theorem near (d : Direction) : neighbour j d ≤ j+1 := by
  cases d <;> simp [neighbour]
  omega

end OwfCommit.GridNP
