import OwfCommit.Circuits.RowSynthesis.Coin

/-! Each logical coin branch is spread uniformly among identical
physical tickets. The total successful branch weight is preserved. -/
namespace OwfCommit.RowSynthesisScale

open Matrix ClassicalInteraction RowSynthesisCoin
open scoped Classical ComplexOrder MatrixOrder
open private OwfCommit.CHVIdealStrategy.sqrt_real_smul from OwfCommit.Extraction.CHV.IdealStrategy
noncomputable section

theorem normalization {d : ℕ} {X : Operator d} (h : X.PosDef) {a : ℝ} (ha : 0 < a) :
    (CFC.sqrt (a • X))⁻¹ = (Real.sqrt a)⁻¹ • (CFC.sqrt X)⁻¹ := by
  have det : IsUnit (CFC.sqrt X).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [pow_two,CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg]
    exact h.isUnit
  rw [OwfCommit.CHVIdealStrategy.sqrt_real_smul _ h.posSemidef _ ha.le]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_nonsing_inv _ det,
    smul_inv_smul₀ (Real.sqrt_pos.mpr ha).ne']

def share (c : Coin) (t : Option Bool) : ℝ := (Real.sqrt (c.size t))⁻¹

theorem share_sq (c : Coin) (t : Option Bool) :
    share c t ^ 2 = (c.size t : ℝ)⁻¹ := by
  rw [share,inv_pow,Real.sq_sqrt (by positivity)]

theorem share_sum (c : Coin) (b : Bool) :
    ∑ _ : Fin (c.size (some b)), (share c (some b))^2 = 1 := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,share_sq,
    mul_inv_cancel₀ (by have := c.size_pos b; positivity)]

theorem factor {N : ℝ} (hN : 0 < N) (c : Coin) (b : Bool) :
    (Real.sqrt (N*c.slots))⁻¹ * (Real.sqrt c.mass)⁻¹ =
      share c (some b) * Real.sqrt ((if b then c.η else 1-c.η) / N) := by
  have t : (0:ℝ) < c.total := by exact_mod_cast c.pos
  have p : (0:ℝ) < c.slots := by exact_mod_cast c.pos.trans_le c.lo
  have r : 0 < (if b then c.η else 1-c.η) := by
    split
    · exact c.η_pos
    · linarith [c.η_le]
  have v := c.mass_pos
  apply (sq_eq_sq₀ (by positivity) (by unfold share; positivity)).mp
  rw [mul_pow,inv_pow,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt v.le,mul_pow,share_sq,
    Real.sq_sqrt (by positivity), c.prob_size,Coin.mass]
  field_simp

end
end OwfCommit.RowSynthesisScale
