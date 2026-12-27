import OwfCommit.Strings.External.PositiveBase

/-!
# Bounding squared interference by a transition

Write X = T(1-2E)P, where T contains Q and QP = 0. Positivity of
(X + gQ) σ (X + gQ)† and tr(Q σ Q) ≤ 1 give the bound without any
normalization of a selected branch. The proof uses Hermiticity of E.
-/
namespace OwfCommit.LengthPositive
open Matrix
open CHVBranchTransport (embed embed_embed)
open EdgeDephasing (selection selectionProjector selection_eq_conjugation selection_trace_le)
open scoped ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500

variable {d : ℕ}

def cross (E σ P Q : Operator d) : ℝ :=
  (E * (P * σ * Q + Q * σ * P)).trace.re

private theorem star_trace (A : Operator d) : Aᴴ.trace.re = A.trace.re := by
  rw [Matrix.trace_conjTranspose]
  rfl

private theorem cross_eq {E σ P Q : Operator d}
    (hE : Eᴴ = E) (hσ : σᴴ = σ) (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    cross E σ P Q = 2 * (E * P * σ * Q).trace.re := by
  have e : (E * Q * σ * P).trace.re = (E * P * σ * Q).trace.re := by
    rw [← star_trace (E * P * σ * Q)]
    simp only [Matrix.conjTranspose_mul,hE,hσ,hP,hQ,← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (Q * σ * P) E]
    simp only [Matrix.mul_assoc]
  rw [cross,mul_add,Matrix.trace_add,Complex.add_re]
  simp only [← Matrix.mul_assoc,e,two_mul]

private theorem expand {σ : Operator d} (hσ : σᴴ = σ) (X Q : Operator d) (t : ℝ) :
    (embed (X + (t : ℂ) • Q) σ).trace.re =
      (embed X σ).trace.re + 2*t*(X*σ*Qᴴ).trace.re + t^2*(embed Q σ).trace.re := by
  have e : (Q * σ * Xᴴ).trace.re = (X * σ * Qᴴ).trace.re := by
    rw [← star_trace (X * σ * Qᴴ)]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hσ,Matrix.mul_assoc]
  have mul_re (z : ℂ) : ((t : ℂ)*z).re = t*z.re := by simp [Complex.mul_re]
  simp only [embed,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,Complex.add_re,mul_re,e]
  ring

private theorem inner {E P Q T : Operator d} (σ : Operator d)
    (orth : Q * P = 0) (sub : Q * T = Q) :
    ((T * reflect E * P) * σ * Q).trace.re = -(2 * (E * P * σ * Q).trace.re) := by
  rw [Matrix.trace_mul_comm ((T * reflect E * P) * σ) Q,
    Matrix.trace_mul_comm (E * P * σ) Q]
  simp only [← Matrix.mul_assoc,sub,reflect,mul_sub,mul_one,Matrix.mul_smul,sub_mul,
    orth,zero_sub,Matrix.smul_mul,Matrix.trace_neg,Matrix.trace_smul,
    smul_eq_mul,Complex.neg_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]

theorem cross_square {E σ P Q T : Operator d}
    (hE : Eᴴ = E) (pos : σ.PosSemidef) (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (orth : Q * P = 0) (sub : Q * T = Q) (small : (embed Q σ).trace.re ≤ 1) :
    (cross E σ P Q)^2 ≤ (embed (T * reflect E * P) σ).trace.re := by
  let g := cross E σ P Q
  let X := T * reflect E * P
  have hσ := pos.isHermitian.eq
  have lin : (X * σ * Qᴴ).trace.re = -g := by
    unfold g X
    rw [hQ,inner σ orth sub,cross_eq hE hσ hP hQ]
  have h : 0 ≤ (embed (X + (g : ℂ) • Q) σ).trace.re :=
    (Complex.nonneg_iff.mp (pos.mul_mul_conjTranspose_same _).trace_nonneg).1
  rw [expand hσ,lin] at h
  have z := mul_le_mul_of_nonneg_left small (sq_nonneg g)
  change g^2 ≤ (embed X σ).trace.re
  linarith

theorem projector_star (p : Fin d → Bool) : (selectionProjector p)ᴴ = selectionProjector p := by
  ext i j : 1
  simp only [selectionProjector,Matrix.diagonal_conjTranspose,Matrix.diagonal_apply]
  split <;> simp

theorem selected (p : Fin d → Bool) (σ : Operator d) :
    selection p σ = embed (selectionProjector p) σ := selection_eq_conjugation _ _

theorem selected_square {E σ : Operator d} (hE : Eᴴ = E)
    (pos : σ.PosSemidef) (small : σ.trace.re ≤ 1) (p q goal : Fin d → Bool)
    (orth : ∀ j, q j = true → p j = false) (sub : ∀ j, q j = true → goal j = true) :
    (cross E σ (selectionProjector p) (selectionProjector q))^2 ≤
      2 * mass goal (reflect E) (selection p σ) := by
  have h : selectionProjector q * selectionProjector p = 0 := by
    ext j k : 1
    simp only [selectionProjector,Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.zero_apply]
    by_cases t : q j = true
    · simp [t,orth j t]
    · simp [t]
  have mem : selectionProjector q * selectionProjector goal = selectionProjector q := by
    ext j k : 1
    simp only [selectionProjector,Matrix.diagonal_mul,Matrix.diagonal_apply]
    by_cases t : q j = true
    · simp [t,sub j t]
    · simp [t]
  have lo := (selection_trace_le q pos).trans small
  rw [selected] at lo
  rw [mass,selected goal,selected p,embed_embed,embed_embed]
  have a := cross_square hE pos (projector_star p) (projector_star q) h mem lo
  linarith

end
end OwfCommit.LengthPositive
