import OwfCommit.Quantum.OutputChannel

/-! Recover the initialized component and replace all remaining weight by the maximally mixed state. The result is independent of the choice of environment coordinates. -/
namespace OwfCommit.StateRecoveryChannel

open Matrix ClassicalInteraction RelationExecution
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {a e : ℕ} (J : Matrix (Fin (a*e)) (Fin a) ℂ) (iso : Jᴴ * J = 1)

def blank (a : ℕ) : Operator a := (a : ℂ)⁻¹ • (1 : Operator a)

def rest := 1 - J * Jᴴ

@[simp] theorem adjoint : (rest J)ᴴ = rest J := by simp [rest]

include iso in
theorem square : rest J * rest J = rest J := by
  rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.mul_assoc J,← Matrix.mul_assoc Jᴴ J,iso,Matrix.one_mul,sub_self,sub_zero]

def weight (a : ℕ) : ℂ := (Real.sqrt (a : ℝ)⁻¹ : ℂ)

theorem weight_sq (a : ℕ) : star (weight a) * weight a = (a : ℂ)⁻¹ := by
  rw [weight,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity),Complex.ofReal_inv,Complex.ofReal_natCast]

def unitRow (u : Fin a) (k : Fin (a*e)) : Matrix (Fin a) (Fin (a*e)) ℂ :=
  fun i j => if i = u then rest J k j else 0

def reset (p : Fin (a * (a*e))) : Matrix (Fin a) (Fin (a*e)) ℂ :=
  weight a • unitRow J (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

theorem unit_gram (u : Fin a) :
    ∑ k, (unitRow J u k)ᴴ * unitRow J u k = (rest J)ᴴ * rest J := by
  ext i j : 1
  rw [Matrix.sum_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp [unitRow]
  · intro l _ ne
    simp [unitRow,ne]

theorem grams : ∑ p, (reset J p)ᴴ * reset J p = (rest J)ᴴ * rest J := by
  rw [← (finProdFinEquiv : Fin a × Fin (a*e) ≃ _).sum_comp,Fintype.sum_prod_type]
  simp only [reset,Equiv.symm_apply_apply,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,mul_comm (weight a) (star (weight a)),weight_sq,← Finset.smul_sum,unit_gram]
  by_cases ha : a = 0
  · subst a
    ext i
    have z := i.isLt
    simp at z
  · have h : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul,inv_mul_cancel₀ h,one_smul]

def channel (h : Jᴴ * J = 1) : OutputChannel.Channel (a*e) a where
  rank := a * (a*e) + 1
  kraus := Fin.cons Jᴴ (reset J)
  complete := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Matrix.conjTranspose_conjTranspose,grams,adjoint,square J h]
    exact add_sub_cancel _ _

theorem unit_entry (σ : Operator (a*e)) (u : Fin a) (k : Fin (a*e)) (i j : Fin a) :
    (unitRow J u k * σ * (unitRow J u k)ᴴ) i j =
      if i = u then if j = u then (rest J * σ * (rest J)ᴴ) k k else 0 else 0 := by
  by_cases hi : i = u <;> by_cases hj : j = u <;>
    simp only [Matrix.mul_apply,unitRow,Matrix.conjTranspose_apply,hi,hj,
      ↓reduceIte,star_zero,mul_zero,zero_mul,Finset.sum_const_zero]

theorem units (σ : Operator (a*e)) :
    ∑ u, ∑ k, unitRow J u k * σ * (unitRow J u k)ᴴ =
      (rest J * σ * (rest J)ᴴ).trace • (1 : Operator a) := by
  ext i j : 1
  rw [Finset.sum_comm,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.sum_apply,unit_entry,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
    Matrix.diag_apply,Matrix.one_apply]
  simp [eq_comm]

theorem resets (σ : Operator (a*e)) :
    ∑ p, reset J p * σ * (reset J p)ᴴ = (rest J * σ * (rest J)ᴴ).trace • blank a := by
  rw [← (finProdFinEquiv : Fin a × Fin (a*e) ≃ _).sum_comp,Fintype.sum_prod_type]
  simp only [reset,Equiv.symm_apply_apply,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,weight_sq,← Finset.smul_sum,units]
  rw [blank,smul_comm,smul_smul]

include iso in
theorem mass (σ : Operator (a*e)) :
    (rest J * σ * (rest J)ᴴ).trace = σ.trace - (Jᴴ * σ * J).trace := by
  rw [Matrix.trace_mul_cycle,adjoint,square J iso,rest,Matrix.sub_mul,Matrix.one_mul,
    Matrix.trace_sub,← Matrix.trace_mul_cycle Jᴴ σ J]

theorem apply (σ : Operator (a*e)) :
    (channel J iso).apply σ = Jᴴ * σ * J + (σ.trace - (Jᴴ * σ * J).trace) • blank a := by
  rw [OutputChannel.Channel.apply,channel,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Matrix.conjTranspose_conjTranspose,resets,mass J iso]

theorem on_input (σ : Operator a) :
    (channel J iso).apply (J * σ * Jᴴ) = σ := by
  rw [apply,← Matrix.mul_assoc,← Matrix.mul_assoc,iso,Matrix.one_mul,Matrix.mul_assoc,
    iso,Matrix.mul_one,Matrix.trace_mul_cycle,iso,Matrix.one_mul,sub_self,zero_smul,add_zero]

end

end OwfCommit.StateRecoveryChannel
