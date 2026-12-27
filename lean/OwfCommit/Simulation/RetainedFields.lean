import OwfCommit.Simulation.CompiledViews

/-!
# Measuring a field in verifier memory

A field is a label on computational basis states. Recording its value
preserves all coherence within a label and removes coherence between
different labels. The channel acts locally on the private register and
keeps the reference intact.
-/
namespace OwfCommit.RetainedView

open Matrix OutputChannel
open CompiledViews (withReference)
open scoped Kronecker
noncomputable section

variable {d m r : ℕ}

private def put (label : Fin d → Fin m) (c : Fin m) :
    Matrix (Fin (d*m)) (Fin d) ℂ :=
  fun x i => if x = finProdFinEquiv (i,c) ∧ c = label i then 1 else 0

/-- Measure the label and append the result in a separate classical
register. Each Kraus operator selects exactly one label. -/
def record (label : Fin d → Fin m) : Channel d (d*m) where
  rank := m
  kraus := put label
  complete := by
    ext i j : 1
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      rw [Finset.sum_eq_single_of_mem (label i) (Finset.mem_univ _)]
      · simp [put, Matrix.mul_apply, apply_ite]
      · intro c _ ne
        simp [Matrix.mul_apply, put, ne]
    · rw [Matrix.one_apply_ne h]
      apply Finset.sum_eq_zero
      intro c _
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro x _
      by_cases e : x = finProdFinEquiv (i,c)
      · subst x
        simp [put,h]
      · simp [put,e]

private theorem slice {D E : ℕ} (K : Matrix (Fin E) (Fin D) ℂ) (ρ : Operator D)
    {x y : Fin E} {i j : Fin D} {s t : ℂ}
    (hx : ∀ k, K x k = if k = i then s else 0)
    (hy : ∀ k, K y k = if k = j then t else 0) :
    (K * ρ * Kᴴ) x y = s * ρ i j * star t := by
  have row (k : Fin D) : (K * ρ) x k = s * ρ i k := by
    simp [Matrix.mul_apply, hx, ite_mul]
  rw [Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, row, hy, apply_ite]

private theorem record_row (label : Fin d → Fin m) (c : Fin m)
    (i : Fin d) (a : Fin m) (u : Fin r) (k : Fin (d*r)) :
    (withReference (record label) r).kraus c
      (finProdFinEquiv (finProdFinEquiv (i,a),u)) k =
      if k = finProdFinEquiv (i,u) then (if a = c ∧ c = label i then 1 else 0) else 0 := by
  obtain ⟨⟨j,v⟩,rfl⟩ := finProdFinEquiv.surjective k
  change (put label c ⊗ₖ (1 : Operator r))
    (finProdFinEquiv.symm (finProdFinEquiv (finProdFinEquiv (i,a),u)))
    (finProdFinEquiv.symm (finProdFinEquiv (j,v))) = _
  by_cases h : i = j
  · subst j
    by_cases e : u = v
    · subst v
      simp [put]
    · simp [put,e,Ne.symm e]
  · simp [put,h,Ne.symm h]

/-- The two classical output indices must agree with each other and with
the field on both private indices. No equality is required of the reference indices. -/
theorem record_entry (label : Fin d → Fin m) (ρ : Operator (d*r))
    (i j : Fin d) (a b : Fin m) (u v : Fin r) :
    (withReference (record label) r).apply ρ
      (finProdFinEquiv (finProdFinEquiv (i,a),u))
      (finProdFinEquiv (finProdFinEquiv (j,b),v)) =
      if a = label i ∧ b = label j ∧ a = b then
        ρ (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) else 0 := by
  let K := fun c : Fin m => (withReference (record label) r).kraus c
  change (∑ c : Fin m, K c * ρ * (K c)ᴴ) _ _ = _
  rw [Matrix.sum_apply]
  have term (c : Fin m) := slice (K c) ρ (record_row label c i a u) (record_row label c j b v)
  simp_rw [term]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · by_cases h : b = a
    · subst b
      by_cases l : a = label i <;> by_cases k : a = label j <;> simp [l,k]
    · simp [h,Ne.symm h]
  · intro c _ ne
    simp [Ne.symm ne]

private theorem discard_row (a : Fin m) (i : Fin d) (u : Fin r)
    (k : Fin ((d*m)*r)) :
    (withReference (discard d m) r).kraus a (finProdFinEquiv (i,u)) k =
      if k = finProdFinEquiv (finProdFinEquiv (i,a),u) then 1 else 0 := by
  obtain ⟨⟨j,v⟩,rfl⟩ := finProdFinEquiv.surjective k
  change ((discard d m).kraus a ⊗ₖ (1 : Operator r))
    (finProdFinEquiv.symm (finProdFinEquiv (i,u)))
    (finProdFinEquiv.symm (finProdFinEquiv (j,v))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
  change (if j = finProdFinEquiv (i,a) then (1 : ℂ) else 0) * (1 : Operator r) u v = _
  by_cases h : j = finProdFinEquiv (i,a)
  · simp [h,Matrix.one_apply,eq_comm]
  · simp [h]

/-- Discard the output field while keeping the entire reference. -/
theorem discard_entry (ρ : Operator ((d*m)*r)) (i j : Fin d) (u v : Fin r) :
    (withReference (discard d m) r).apply ρ (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) =
      ∑ a : Fin m, ρ (finProdFinEquiv (finProdFinEquiv (i,a),u))
        (finProdFinEquiv (finProdFinEquiv (j,a),v)) := by
  let K := fun a : Fin m => (withReference (discard d m) r).kraus a
  change (∑ a : Fin m, K a * ρ * (K a)ᴴ) _ _ = _
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [slice (K a) ρ (discard_row a i u) (discard_row a j v), star_one, one_mul, mul_one]

/-- Reading and then discarding the value dephases only different labels. -/
theorem discard_record_entry (label : Fin d → Fin m) (ρ : Operator (d*r))
    (i j : Fin d) (u v : Fin r) :
    (withReference (discard d m) r).apply ((withReference (record label) r).apply ρ)
      (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) =
      if label i = label j then ρ (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) else 0 := by
  rw [discard_entry, Finset.sum_eq_single_of_mem (label i) (Finset.mem_univ _)]
  · simp [record_entry]
  · intro a _ ne
    simp [record_entry,ne]

/-- For an already classical field, forgetting the copy restores the original
joint state, including its correlations with the reference. -/
theorem discard_record (label : Fin d → Fin m) (ρ : Operator (d*r))
    (h : ∀ i j, label i ≠ label j → ∀ u v : Fin r,
      ρ (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) = 0) :
    (withReference (discard d m) r).apply ((withReference (record label) r).apply ρ) = ρ := by
  ext x y : 1
  obtain ⟨⟨i,u⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,v⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [discard_record_entry]
  split
  · rfl
  · rename_i ne
    exact (h i j ne u v).symm

end
end OwfCommit.RetainedView
