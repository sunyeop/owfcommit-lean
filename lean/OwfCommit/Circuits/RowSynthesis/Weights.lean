import OwfCommit.Circuits.RowSynthesis.Trial
import OwfCommit.Circuits.EffectBounds.Laws

/-! A comparison for all future continuation effects. Weighted squares
convert an aggregate Gram estimate to a linear bound, even when many
fine paths share a single report. -/
namespace OwfCommit.RowSynthesisWeights

open Matrix ClassicalInteraction HeavyParentInstrument EffectBound
open RowSynthesisBlock RowSynthesisTrial
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 500000

variable {d : ℕ} {t : ℝ}

theorem scale {S T : Operator d} (h : S ≤ T) (ht : 0 ≤ t) : t • S ≤ t • T := by
  apply Matrix.le_iff.mpr
  rw [← smul_sub]
  exact (Matrix.le_iff.mp h).smul ht

theorem weighted (ht : 0 < t) (A B E : Operator d) (lo : 0 ≤ E) (hi : E ≤ 1) :
    Aᴴ * E * A - Bᴴ * E * B ≤
      t • (Aᴴ * E * A) + t⁻¹ • ((A-B)ᴴ * (A-B)) := by
  let D := A-B
  have pos := lo.posSemidef
  have p := (pos.conjTranspose_mul_mul_same (t • A - D)).smul (inv_nonneg.mpr ht.le)
  have q : t • (Aᴴ * E * A) + t⁻¹ • (Dᴴ * E * D) - (Aᴴ * E * A - Bᴴ * E * B) =
      t⁻¹ • ((t • A-D)ᴴ * E * (t • A-D)) + Dᴴ * E * D := by
    apply (smul_right_injective _ ht.ne')
    simp only [smul_add,smul_sub,smul_inv_smul₀ ht.ne',D,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul,star_trivial,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul]
    module
  refine le_trans (b := t • (Aᴴ * E * A) + t⁻¹ • (Dᴴ * E * D)) ?_ ?_
  · apply Matrix.le_iff.mpr
    rw [q]
    exact p.add (pos.conjTranspose_mul_mul_same D)
  · apply add_le_add_right
    apply scale _ (by positivity)
    simpa only [Matrix.mul_one] using squeeze hi D

variable {X Ω H : Type} [Fintype Ω] [Fintype H]

theorem near (ht : 0 < t) (S : Program (Option X) d) (ideal success : Ω → Operator d)
    (out : Ω → Option X) (D : Matrix H (Fin d) ℂ) (mem : H → Fin d)
    (ok : (∑ a, (success a)ᴴ * success a) + Dᴴ * D = 1)
    (effect : ∀ E : Option X → Operator d, E none = 0 →
      pull S E = ∑ a, (ideal a)ᴴ * E (out a) * ideal a)
    (err : (∑ a, (ideal a - success a)ᴴ * (ideal a - success a)) ≤ t^2 • (1:Operator d)) :
    Near S (trial success out D mem ok) (2*t) := by
  intro E none lo hi
  have bound := pull_le_one S hi
  rw [effect E none] at bound
  rw [effect E none,pull_trial _ _ _ _ _ E none,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun a _ =>
    weighted ht (ideal a) (success a) (E (out a)) (lo _) (hi _)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum]
  refine (add_le_add (scale bound ht.le) (scale err (by positivity : 0 ≤ t⁻¹))).trans_eq ?_
  rw [smul_smul,pow_two,inv_mul_cancel_left₀ ht.ne',two_mul,add_smul]

end
end OwfCommit.RowSynthesisWeights
