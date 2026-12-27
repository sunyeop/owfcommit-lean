import OwfCommit.Quantum.InstrumentComposition
import OwfCommit.Simulation.MatrixSessionHybrid
import Mathlib.Analysis.Matrix.Order

/-!
# Combining selected branches into a channel

Choose one outcome from each of finitely many instruments. If the sum of their output traces
is one on every normalized input, the selected Kraus operators form a channel whose action is
the branch sum even with a reference system.
-/
namespace OwfCommit.InstrumentCollection

open ClassicalInteraction Matrix MatrixSessionHybrid
open scoped ComplexOrder Kronecker MatrixOrder

noncomputable section

private def push {d r : ℕ} {α : Type*} [Fintype α]
    (K : α → Operator d) (ρ : JointOperator d r) : JointOperator d r :=
  ∑ a, let A := extendReference d r (K a)
       A * ρ * Aᴴ

private theorem extend_complete {d r : ℕ} (K : Operator d) :
    (extendReference d r K)ᴴ * extendReference d r K =
      extendReference d r (Kᴴ * K) := by
  change (K ⊗ₖ (1 : Operator r))ᴴ * (K ⊗ₖ (1 : Operator r)) =
    (Kᴴ * K) ⊗ₖ (1 : Operator r)
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

private theorem trace_push {d r : ℕ} {α : Type*} [Fintype α]
    (K : α → Operator d) (ρ : JointOperator d r) :
    (push K ρ).trace = ((extendReference d r (∑ a, (K a)ᴴ * K a)) * ρ).trace := by
  rw [push, Matrix.trace_sum, map_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.trace_mul_cycle, extend_complete]

private theorem trace_pair_pos {d : ℕ} (T : JointOperator d 1)
    (normalize : ∀ ρ : Density d 1, (T * ρ.matrix).trace = 1)
    (ρ : JointOperator d 1) (hρ : ρ.PosSemidef) :
    (T * ρ).trace = ρ.trace := by
  have hreal : ρ.trace = (ρ.trace.re : ℂ) :=
    Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm)
  by_cases h0 : ρ.trace.re = 0
  · have hz : ρ = 0 := hρ.trace_eq_zero_iff.mp (by rw [hreal, h0, Complex.ofReal_zero])
    simp [hz]
  · let s := ρ.trace.re
    have hs : s ≠ 0 := h0
    have hnorm : (s⁻¹ • ρ).trace = 1 := by
      rw [Matrix.trace_smul, Complex.real_smul, hreal, ← Complex.ofReal_mul, inv_mul_cancel₀ hs]
      rfl
    have hn := normalize ⟨s⁻¹ • ρ, hρ.smul (inv_nonneg.mpr (Complex.nonneg_iff.mp hρ.trace_nonneg).1), hnorm⟩
    simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv] at hn
    have hc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hv := congrArg ((s : ℂ) * ·) hn
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, mul_one] at hv
    exact hv.trans hreal.symm

private theorem eq_one_of_trace_pair {α : Type*} [Fintype α] [DecidableEq α]
    (T : Matrix α α ℂ) (hT : T.IsHermitian)
    (h : ∀ (ρ : Matrix α α ℂ), ρ.PosSemidef → (T * ρ).trace = ρ.trace) : T = 1 := by
  have h₁ (x : α → ℂ) :
      star x ⬝ᵥ ((T - 1) *ᵥ x) = 0 := by
    rw [dotProduct_comm, ← Matrix.trace_vecMulVec, ← Matrix.mul_vecMulVec, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub, h _ (Matrix.posSemidef_vecMulVec_self_star x), sub_self]
  have h₂ (x : α → ℂ) :
      star x ⬝ᵥ ((1 - T) *ᵥ x) = 0 := by
    rw [dotProduct_comm, ← Matrix.trace_vecMulVec, ← Matrix.mul_vecMulVec, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub, h _ (Matrix.posSemidef_vecMulVec_self_star x), sub_self]
  refine le_antisymm (Matrix.le_iff.mpr ?_) (Matrix.le_iff.mpr ?_)
  · exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub hT) fun x => (h₂ x).symm ▸ le_rfl
  · exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hT.sub Matrix.isHermitian_one) fun x => (h₁ x).symm ▸ le_rfl

private theorem complete_of_trace {d : ℕ} {α : Type*} [Fintype α] (K : α → Operator d)
    (h : ∀ ρ : Density d 1, (push K ρ.matrix).trace = 1) :
    (∑ a, (K a)ᴴ * K a) = 1 := by
  let A : Operator d := ∑ a, (K a)ᴴ * K a
  let T := extendReference d 1 A
  have hA : A.PosSemidef := Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_conjTranspose_mul_self (K a)
  have hT : T.PosSemidef := hA.kronecker Matrix.PosSemidef.one
  have ht : T = 1 := eq_one_of_trace_pair T hT.1 (trace_pair_pos T (fun ρ => by simpa [T, A, trace_push] using h ρ))
  ext i j : 1
  have hh := congrArg (fun Q : JointOperator d 1 => Q (i, 0) (j, 0)) ht
  change (A ⊗ₖ (1 : Operator 1)) (i, 0) (j, 0) = _ at hh
  simpa [A, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq] using hh

private abbrev records {d : ℕ} {α Ω : Type} [Fintype α] [Fintype Ω]
    (I : α → Instrument Ω d) (select : α → Ω) :=
  Σ i, Fin ((I i).rank (select i))

private def packed {d : ℕ} {α Ω : Type} [Fintype α] [Fintype Ω]
    (I : α → Instrument Ω d) (select : α → Ω) :
    records I select ≃ Fin (Fintype.card (records I select)) :=
  Fintype.equivFin _

private def matrix {d : ℕ} {α Ω : Type} [Fintype α] [Fintype Ω]
    (I : α → Instrument Ω d) (select : α → Ω) (j : records I select) : Operator d :=
  (I j.1).kraus (select j.1) j.2

private theorem push_records {d r : ℕ} {α Ω : Type} [Fintype α] [Fintype Ω]
    (I : α → Instrument Ω d) (select : α → Ω) (ρ : JointOperator d r) :
    push (matrix I select) ρ = ∑ i, (I i).branch (select i) ρ := by
  rw [push]
  change (∑ j : Σ i, Fin ((I i).rank (select i)),
    extendReference d r (matrix I select j) * ρ * (extendReference d r (matrix I select j))ᴴ) = _
  rw [Fintype.sum_sigma]
  rfl

/-- Collect designated branches into one channel when their total trace on
all normalized inputs is one. The output is their unnormalized matrix sum. -/
def collect {d : ℕ} {α Ω : Type} [Fintype α] [Fintype Ω]
    (I : α → Instrument Ω d) (select : α → Ω) (complete : ∀ ρ : Density d 1,
      (∑ i, (I i).branch (select i) ρ.matrix).trace = 1) : Instrument Unit d where
  rank _ := Fintype.card (records I select)
  kraus _ j := matrix I select ((packed I select).symm j)
  complete := by
    rw [Fintype.sum_unique, ← (packed I select).sum_comp]
    simp only [Equiv.symm_apply_apply]
    exact complete_of_trace (matrix I select) fun ρ => by rw [push_records, complete]

theorem collect_branch {d r : ℕ} {α Ω : Type} [Fintype α] [Fintype Ω]
    (I : α → Instrument Ω d) (select : α → Ω) (complete : ∀ ρ : Density d 1,
      (∑ i, (I i).branch (select i) ρ.matrix).trace = 1) (ρ : JointOperator d r) :
    (collect I select complete).branch () ρ = ∑ i, (I i).branch (select i) ρ := by
  simp only [collect]
  change (∑ j, let A := extendReference d r (matrix I select ((packed I select).symm j))
    A * ρ * Aᴴ) = _
  rw [← (packed I select).sum_comp]
  simp only [Equiv.symm_apply_apply]
  exact push_records I select ρ

end
end OwfCommit.InstrumentCollection
