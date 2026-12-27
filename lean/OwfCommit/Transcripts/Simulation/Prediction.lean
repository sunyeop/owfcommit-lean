import OwfCommit.Transcripts.Simulation.Recovery
import OwfCommit.Transcripts.Simulation.Gentle

/-!
# Recovering an external classical record with small prediction error

The error is the sum of probabilities of the inconsistent outcomes when
measuring the retained basis label and the separately recorded value. The
estimate on joint quantum tests retains the whole reference system.
-/
namespace OwfCommit.TranscriptBridge
open Matrix ClassicalInteraction OutputChannel CompiledViews
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 750000

variable {d m r : ℕ} (label : Fin d → Fin m)

/-- Probability of reading an incorrect record on a normalized joint state. -/
def predictionError (σ : JointOperator (d*m) r) : ℝ :=
  ∑ i : Fin d, ∑ a : Fin m, ∑ u : Fin r,
    if a = label i then 0 else (σ (finProdFinEquiv (i,a),u) (finProdFinEquiv (i,a),u)).re

theorem predictionError_zero {σ : JointOperator (d*m) r} (h : Decodes label σ) :
    predictionError label σ = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun u _ => ?_
  by_cases e : a = label i
  · rw [ite_eq_left e]
  · rw [ite_eq_right e, h i a u e, Complex.zero_re]

private abbrev idx (i : Fin d) (a : Fin m) (u : Fin r) : Fin ((d*m)*r) :=
  finProdFinEquiv (finProdFinEquiv (i,a),u)

private def bad (r : ℕ) : Operator ((d*m)*r) := Matrix.diagonal fun k =>
  let x : Fin (d*m) × Fin r := finProdFinEquiv.symm k
  let y : Fin d × Fin m := finProdFinEquiv.symm x.1
  if y.2 = label y.1 then 0 else 1

private theorem bad_entry (ρ : Operator ((d*m)*r)) (i j : Fin d)
    (a b : Fin m) (u v : Fin r) :
    (bad label r * ρ * (bad label r)ᴴ) (idx i a u) (idx j b v) =
      if a ≠ label i ∧ b ≠ label j then ρ (idx i a u) (idx j b v) else 0 := by
  rw [bad,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [idx,Pi.star_apply,Equiv.symm_apply_apply]
  by_cases h : a = label i <;> by_cases e : b = label j <;> simp [h,e]

private theorem good_entry (ρ : Operator ((d*m)*r)) (i j : Fin d)
    (a b : Fin m) (u v : Fin r) :
    ((1-bad label r) * ρ * (1-bad label r)ᴴ : Operator ((d*m)*r)) (idx i a u) (idx j b v) =
      if a = label i ∧ b = label j then ρ (idx i a u) (idx j b v) else 0 := by
  rw [bad,← Matrix.diagonal_one,Matrix.diagonal_sub]
  rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [idx,Pi.star_apply,Equiv.symm_apply_apply]
  by_cases h : a = label i <;> by_cases e : b = label j <;> simp [h,e]

private theorem mass (σ : JointOperator (d*m) r) :
    (bad label r * jointToOperator σ * (bad label r)ᴴ).trace.re = predictionError label σ := by
  let f (k : Fin ((d*m)*r)) := (bad label r * jointToOperator σ * (bad label r)ᴴ) k k
  change (∑ k, f k).re = _
  rw [← finProdFinEquiv.sum_comp f,Fintype.sum_prod_type,← finProdFinEquiv.sum_comp
      (fun x : Fin (d*m) => ∑ u : Fin r, f (finProdFinEquiv (x,u))),
      Fintype.sum_prod_type]
  simp only [Complex.re_sum,predictionError]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun u _ => ?_
  change ((bad label r * jointToOperator σ * (bad label r)ᴴ) (idx i a u) (idx i a u)).re = _
  rw [bad_entry]
  simp only [idx,jointToOperator,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  by_cases e : a = label i <;> simp [e]

private def predict (ρ : Operator ((d*m)*r)) : Operator ((d*m)*r) :=
  (withReference (RetainedView.record label) r).apply
    ((withReference (discard d m) r).apply ρ)

private theorem split_prediction (σ : JointOperator (d*m) r) (cq : ClassicalLog σ) :
    let B := bad label r
    let ρ := jointToOperator σ
    predict label ρ = (1-B) * ρ * (1-B)ᴴ + predict label (B * ρ * Bᴴ) := by
  ext x y : 1
  obtain ⟨⟨x,u⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨y,v⟩,rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [Matrix.add_apply,good_entry label _ i j a b u v,predict,predict,RetainedView.record_entry,
    RetainedView.record_entry,RetainedView.discard_entry,RetainedView.discard_entry]
  by_cases okay : a = label i ∧ b = label j
  · rw [ite_eq_left okay]
    by_cases e : a = b
    · subst b
      rw [ite_eq_left ⟨okay.1,okay.2,rfl⟩,ite_eq_left ⟨okay.1,okay.2,rfl⟩]
      have h : jointToOperator σ (idx i a u) (idx j a v) =
          ∑ c : Fin m, if c = a then jointToOperator σ (idx i c u) (idx j c v) else 0 := by simp
      rw [h,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      rw [bad_entry label _ i j c c u v]
      by_cases z : c = a
      · subst c
        simp [idx,okay.1]
      · simp [idx,← okay.1,← okay.2,z]
    · rw [ite_eq_right (fun h => e h.2.2),ite_eq_right (fun h => e h.2.2),add_zero]
      simp only [idx,jointToOperator,Matrix.submatrix_apply,Equiv.symm_apply_apply,
        ← sector_entry a b σ i j u v,cq a b e]
      rfl
  · have wrong : ¬ (a = label i ∧ b = label j ∧ a = b) :=
      fun h => okay ⟨h.1,h.2.1⟩
    rw [ite_eq_right wrong,ite_eq_right okay,ite_eq_right wrong,add_zero]

/-- A basis predictor need only be accurate on the real run. The test is
arbitrary on the private output, classical log and reference together. -/
theorem test_prediction (σ : JointOperator (d*m) r) (cq : ClassicalLog σ)
    (hp : (jointToOperator σ).PosSemidef) (hn : (jointToOperator σ).trace = 1)
    {T : Operator ((d*m)*r)} (ht : T.PosSemidef) (hc : (1-T).PosSemidef)
    {e : ℝ} (small : predictionError label σ ≤ e) :
    (T * jointToOperator σ).trace.re ≤
      (T * (withReference (RetainedView.record label) r).apply
        ((withReference (discard d m) r).apply (jointToOperator σ))).trace.re +
      2 * Real.sqrt e := by
  let B := bad label r
  have hg := gentle hp hn ht hc B ((mass label σ).trans_le small)
  have pos : (predict label (B * jointToOperator σ * Bᴴ)).PosSemidef :=
    Channel.apply_pos _ (Channel.apply_pos _ (hp.mul_mul_conjTranspose_same B))
  refine hg.trans (add_le_add_left ?_ _)
  change _ ≤ (T * predict label (jointToOperator σ)).trace.re
  rw [split_prediction label σ cq, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact le_add_of_nonneg_right (test_nonneg ht pos)

end
end OwfCommit.TranscriptBridge
