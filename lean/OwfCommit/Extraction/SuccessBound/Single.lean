import OwfCommit.Extraction.SuccessBound.Sums

/-! The no-record and one-record terms compare to their physical
scores for each original target, before averaging over the target. -/
namespace OwfCommit.ExtractionBoundSingle

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ExtractionBoundPaths ExtractionBoundMass ExtractionBoundSums CHVPublicHonest
open CHVPublicSchedule CHVIdealStrategy
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d k r : ℕ} (S : Sender d) (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
  (T : Transcript → Operator d) (H : Transcript)
  (E : Family r k (Operator d)) (x : Bits (k+r))

theorem normal_bound
    (terminal : ∀ τ v, lookup τ v = x → ∀ σ, σ.PosSemidef →
      (∑ u, score (E τ u v) σ) ≤ score (T (finish H τ)) σ)
    {ρ : Operator d} (hρ : ρ.PosSemidef) :
    restrict (r := r) (k := k) second x
      (fun τ u v => score (E τ u v) (push (normalPath S η hp hu H τ v) ρ)) ≤
        score (S.effect η hp hu k 0 T r none H x) ρ := by
  induction r generalizing H ρ with
  | zero =>
    rw [restrict_start]
    simp only [normalPath,ExtractionBoundIdentity.segment_self,push_one]
    have ht := terminal () x rfl ρ hρ
    simp only [finish,encodeFrom,List.append_nil] at ht
    exact ht
  | succ r ih =>
    rw [restrict_step,no_record]
    apply Finset.sum_le_sum
    intro h _
    let b := want x h
    have tail_le := ih (appendRow 0 H h b) (fun τ => E (extend h b τ)) (Fin.tail x)
      (fun τ v hv σ pos => by
        rw [← finish_extend]
        exact terminal _ v ((lookup_extend h b τ v x).mpr ⟨rfl,hv⟩) σ pos)
      (push_pos (live S η hp hu H h x) hρ)
    refine le_trans (le_of_eq ?_) tail_le
    apply restrict_congr
    intro τ u v hv
    rw [normal_extend, (lookup_extend h b τ v x).mpr ⟨rfl,hv⟩,push_mul]

theorem mark_push (x : Bits (k+1)) (ρ : Operator d) :
    push (mark S η hp hu H x) ρ =
      (2:ℝ) • push (S.record η hp hu H (0+H.length) (some x)) ρ :=
  push_scale (by norm_num : (0:ℝ) ≤ 2) _ _

def mask (τ : PublicTranscript r k) (u v : Bits k) :=
  if lookup τ u = x then E τ u v else 0

theorem score_mask (τ : PublicTranscript r k) (u v : Bits k) (ρ : Operator d) :
    score (mask E x τ u v) ρ = if lookup τ u = x then score (E τ u v) ρ else 0 := by
  unfold mask
  split <;> simp

theorem single_start (E : Family (r+1) k (Operator d)) (x : Bits (k+(r+1)))
    (terminal : ∀ τ v σ, σ.PosSemidef →
      (∑ u, if lookup τ u = x then score (E τ u v) σ else 0) ≤ score (T (finish H τ)) σ)
    {ρ : Operator d} (hρ : ρ.PosSemidef) :
    restrict (r := r+1) (k := k) first x
      (fun τ u v => score (E τ u v) (push (singlePath S η hp hu H τ u v 0) ρ)) ≤
        2 * score (S.effect η hp hu k 0 T (r+1) (some 0) H x) ρ := by
  unfold restrict
  rw [total_by second,record_now,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have bound := normal_bound S η hp hu T H (mask E x) z
    (fun τ v _ σ pos => by simpa only [score_mask] using terminal τ v σ pos)
    (push_pos (mark S η hp hu H z) hρ)
  refine le_trans (le_of_eq ?_) (bound.trans_eq ?_)
  · apply restrict_congr
    intro τ u v hv
    change lookup τ v = z at hv
    simp only [first,single_zero,push_mul,hv,score_mask]
  · rw [mark_push,score_scale]

theorem single_bound (j : Fin r)
    (terminal : ∀ τ v σ, σ.PosSemidef →
      (∑ u, if lookup τ u = x then score (E τ u v) σ else 0) ≤ score (T (finish H τ)) σ)
    {ρ : Operator d} (hρ : ρ.PosSemidef) :
    restrict (r := r) (k := k) first x
      (fun τ u v => score (E τ u v) (push (singlePath S η hp hu H τ u v j.val) ρ)) ≤
        2 * score (S.effect η hp hu k 0 T r (some j) H x) ρ := by
  induction r generalizing H ρ with
  | zero => exact j.elim0
  | succ r ih =>
    refine Fin.cases (single_start S η hp hu T H E x terminal hρ) (fun i => ?_) j
    rw [restrict_step,record_later,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    let b := want x h
    have tail_le := ih (appendRow 0 H h b) (fun τ => E (extend h b τ)) (Fin.tail x) i
      (fun τ v σ pos => by
        rw [← finish_extend]
        simpa only [lookup_extend,b,true_and] using terminal (extend h b τ) v σ pos)
      (push_pos (live S η hp hu H h x) hρ)
    refine le_trans (le_of_eq ?_) tail_le
    apply restrict_congr
    intro τ u v hv
    rw [Fin.val_succ,single_extend, (lookup_extend h b τ u x).mpr ⟨rfl,hv⟩,push_mul]

end
end OwfCommit.ExtractionBoundSingle
