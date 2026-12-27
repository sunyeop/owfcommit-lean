import OwfCommit.Extraction.SuccessBound.Sums

/-! The accepted honest norm is the genuine forward experiment, with
one factor of 2(1-η) per processed row. No purity hypothesis is needed. -/
namespace OwfCommit.ExtractionBoundHonest

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ExtractionBoundPaths ExtractionBoundMass ExtractionBoundSums CHVPublicHonest
open CHVPublicSchedule
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d k r w : ℕ} (S : Sender d) (η : ℝ) (hu : η ≤ 1/2)

def growth (η : ℝ) := 2 * (1-η)

theorem growth_nonneg (h : η ≤ 1/2) : 0 ≤ growth η := by unfold growth; linarith

include hu in
theorem row_score (H : Transcript) (h : Bits w) (b : Bool) (E ρ : Operator d) :
    score E (push (scaledRow S η H h b) ρ) =
      growth η * ((PMF.uniformOfFintype (Bits w)) h).toReal *
        score (pullback (S.read H b * S.gate H (encodeRow (0+H.length) h)) E) ρ := by
  have hn : 0 ≤ 1-η := by linarith
  rw [scaledRow,push_scale (by positivity),score_scale,score_pb, PMF.uniformOfFintype_apply]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, growth, div_eq_mul_inv, mul_assoc]

include hu in
theorem scaled_mass (w : ℕ) (H : Transcript) (ρ : Operator d) :
    (∑ h : Bits w, ∑ b, (push (scaledRow S η H h b) ρ).trace.re) = growth η * ρ.trace.re := by
  have rows (h : Bits w) :
      ∑ b, (push (S.read H b * S.gate H (encodeRow (0+H.length) h)) ρ).trace.re = ρ.trace.re := by
    simpa only [Sender.instrument,Fintype.sum_unique] using
      instrument_mass (S.instrument H (encodeRow (0+H.length) h)) ρ
  have hc : (Fintype.card (Bits w) : ℝ) ≠ 0 := by positivity
  have hn : 0 ≤ 1-η := by linarith
  simp only [scaledRow,push_scale (show 0 ≤ 2*((1-η)/(Fintype.card (Bits w) : ℝ)) by positivity),
    trace_scale,← Finset.mul_sum,rows,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,growth]
  field_simp

include hu in
theorem honest_total (T : Transcript → Operator d) (H : Transcript)
    (E : Family r k (Operator d))
    (terminal : ∀ τ σ, σ.PosSemidef →
      (∑ u, ∑ v, score (E τ u v) σ) = score (T (finish H τ)) σ)
    {ρ : Operator d} (hρ : ρ.PosSemidef) :
    total (fun τ u v => score (E τ u v) (push (honestPath S η H τ) ρ)) =
      growth η ^ r * score (CHVJoinedHonest.effect S k 0 T r H) ρ := by
  induction r generalizing H ρ with
  | zero =>
    rw [total,sum_start,pow_zero,one_mul]
    simpa only [honestPath,ExtractionBoundIdentity.segment_self,push_one,
      CHVJoinedHonest.effect,finish,encodeFrom,List.append_nil] using terminal () ρ hρ
  | succ r ih =>
    rw [total_step,CHVJoinedHonest.effect,score_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [score_smul,score_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have tail_eq := ih (appendRow 0 H h b) (fun τ => E (extend h b τ))
      (fun τ σ pos => by rw [← finish_extend]; exact terminal _ _ pos)
      (push_pos (scaledRow S η H h b) hρ)
    simp only [honest_extend,push_mul]
    rw [tail_eq,row_score S η hu,pow_succ]
    ring

end
end OwfCommit.ExtractionBoundHonest
