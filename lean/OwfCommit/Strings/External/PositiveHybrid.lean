import OwfCommit.Strings.External.PositiveMatrix

/-!
# Joint validity and the prefix marker

The measured prefix is kept as a sum of unnormalized states. The
interference bound can be applied to their sum, with a single trace
budget shared by all prefixes.
-/
namespace OwfCommit.LengthPositive

open Matrix
open EdgeDephasing (selection selectionProjector)
open CHVBranchTransport (embed)
open scoped Classical ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2500

open private OwfCommit.StringCommitment.sum_marker from OwfCommit.Strings.Score

variable {d k : ℕ}

def left (ok bit : Fin d → Bool) (j : Fin d) := ok j && !(bit j)
def right (ok bit : Fin d → Bool) (j : Fin d) := ok j && bit j

theorem mass_sum {ι : Type} [Fintype ι] (goal : Fin d → Bool) (R : Operator d)
    (σ : ι → Operator d) : mass goal R (∑ i, σ i) = ∑ i, mass goal R (σ i) := by
  simp only [mass,selected,embed,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,
    Complex.re_sum,Finset.sum_div]

variable (ok bit : Fin d → Bool) (tag : Fin d → Bits k) {σ τ : Operator d}
  (prefixState : ∀ a b, τ a b = if tag a = tag b then selection ok σ a b else 0)

include prefixState in
theorem source_sum :
    (∑ y, selection (source ok bit tag y) σ) = selection (left ok bit) τ := by
  ext a b : 1
  have e := OwfCommit.StringCommitment.sum_marker (left ok bit) tag σ a b
  refine e.trans ?_
  simp only [selection,prefixState,left]
  by_cases h : tag a = tag b
  · simp only [h,ite_true]
    by_cases ha : ok a = true <;> by_cases hb : ok b = true <;> simp [ha,hb]
  · simp [h]

theorem cross_state (τ : Operator d) (supported : ∀ a b, (ok a && ok b) = false → τ a b = 0) :
    τ - XorHybrid.dephase bit τ =
      selectionProjector (left ok bit) * τ * selectionProjector (right ok bit) +
      selectionProjector (right ok bit) * τ * selectionProjector (left ok bit) := by
  ext a b : 1
  simp only [Matrix.sub_apply,Matrix.add_apply,XorHybrid.dephase,selectionProjector,
    Matrix.mul_diagonal,Matrix.diagonal_mul,left,right]
  cases h : ok a && ok b
  · simp [supported a b h]
  · simp only [Bool.and_eq_true] at h
    by_cases ia : bit a = true <;> by_cases ib : bit b = true <;> simp [h.1,h.2,ia,ib]

include prefixState in
theorem hybrid_square {E : Operator d} (hE : Eᴴ = E)
    (pos : τ.PosSemidef) (small : τ.trace.re ≤ 1) (goal : Fin d → Bool)
    (sub : ∀ j, right ok bit j = true → goal j = true) :
    ((E * τ).trace.re - (E * XorHybrid.dephase bit τ).trace.re)^2 ≤
      2 * delta ok goal bit tag (reflect E) σ := by
  have supported : ∀ a b, (ok a && ok b) = false → τ a b = 0 := by
    intro a b h
    simp [prefixState,selection,h]
  have orth : ∀ j, right ok bit j = true → left ok bit j = false := by
    intro j h
    simp only [right,Bool.and_eq_true] at h
    simp [left,h.2]
  rw [← Complex.sub_re,← Matrix.trace_sub,← mul_sub,cross_state ok bit τ supported,
    delta,← mass_sum,source_sum ok bit tag prefixState]
  exact selected_square hE pos small _ _ _ orth sub

end
end OwfCommit.LengthPositive
