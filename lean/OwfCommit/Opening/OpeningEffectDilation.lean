import OwfCommit.Quantum.InstrumentDilation

/-! An arbitrary opening test effect is an orthogonal projection after
appending one initialized qubit. This is an algebraic dilation. -/
namespace OwfCommit.OpeningEffectDilation

open Matrix RewindCircuit ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

private def blank (d : ℕ) : Rect d (d*2) := InstrumentDilation.zeroEmbedding d (0 : Fin 2)

private theorem blank_adjoint_mul (d : ℕ) : (blank d)ᴴ * blank d = 1 := by
  ext i j
  by_cases equal : i = j
  · subst j
    simp [blank, InstrumentDilation.zeroEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite]
  · simp [blank, InstrumentDilation.zeroEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
      mul_ite, Matrix.one_apply_ne equal, Ne.symm equal]

/-- Append an initialized rail, leaving every original basis label intact. -/
def lift (d : ℕ) : OpeningSpace d →ₗᵢ[ℂ] OpeningSpace (d*2) where
  toLinearMap := (clm (blank d)).toLinearMap
  norm_map' := by
    apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2
    rw [← clm_adjoint, ← clm_mul, blank_adjoint_mul, clm_one]

@[simp] theorem lift_apply (v : OpeningSpace d) (i : Fin d) (rail : Fin 2) :
    lift d v (finProdFinEquiv (i,rail)) = if rail = 0 then v i else 0 := by
  change (blank d *ᵥ WithLp.ofLp v) (finProdFinEquiv (i,rail)) = _
  by_cases zero : rail = 0
  · subst rail
    simp [blank, InstrumentDilation.zeroEmbedding, Matrix.mulVec, dotProduct, ite_mul]
  · simp [blank, InstrumentDilation.zeroEmbedding, Matrix.mulVec, dotProduct, zero]

variable (E : Operator d)

private def read : Rect (d*2) d := fun i j =>
  let row := (finProdFinEquiv.symm j : Fin d × Fin 2)
  if row.2 = 0 then CFC.sqrt E i row.1 else CFC.sqrt (1-E) i row.1

private theorem read_coordinate (i j : Fin d) (rail : Fin 2) :
    read E i (finProdFinEquiv (j,rail)) =
      if rail = 0 then CFC.sqrt E i j else CFC.sqrt (1-E) i j := by
  simp [read]

private theorem read_mul_read_adjoint (positive : E.PosSemidef) (complement : (1-E).PosSemidef) :
    read E * (read E)ᴴ = 1 := by
  have extend : read E * (read E)ᴴ =
      CFC.sqrt E * (CFC.sqrt E)ᴴ + CFC.sqrt (1-E) * (CFC.sqrt (1-E))ᴴ := by
    ext i j : 1
    rw [Matrix.mul_apply, ← (finProdFinEquiv : Fin d × Fin 2 ≃ Fin (d*2)).sum_comp]
    simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, read_coordinate,
      ite_true, Ne.symm Fin.zero_ne_one, ite_false, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_add_distrib]
  rw [extend, sqrt_factor E positive, sqrt_factor (1-E) complement]
  abel

private theorem read_blank : read E * blank d = CFC.sqrt E := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp [blank, InstrumentDilation.zeroEmbedding, mul_ite, read_coordinate]

private def acceptMatrix : Operator (d*2) := (read E)ᴴ * read E

private theorem acceptMatrix_star : (acceptMatrix E)ᴴ = acceptMatrix E := by
  simp [acceptMatrix, Matrix.conjTranspose_mul]

private theorem acceptMatrix_sq (positive : E.PosSemidef) (complement : (1-E).PosSemidef) :
    acceptMatrix E * acceptMatrix E = acceptMatrix E := by
  unfold acceptMatrix
  calc
    _ = (read E)ᴴ * (read E * (read E)ᴴ) * read E := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [read_mul_read_adjoint E positive complement, Matrix.mul_one]

private theorem projective (positive : E.PosSemidef) (complement : (1-E).PosSemidef) :
    IsStarProjection (clm (acceptMatrix E)) where
  isIdempotentElem := by
    change (clm (acceptMatrix E)).comp (clm (acceptMatrix E)) = clm (acceptMatrix E)
    rw [← clm_mul, acceptMatrix_sq E positive complement]
  isSelfAdjoint := by
    change (clm (acceptMatrix E)).adjoint = clm (acceptMatrix E)
    rw [← clm_adjoint, acceptMatrix_star]

/-- The accepting subspace of the dilated test. -/
def accept : Submodule ℂ (OpeningSpace (d*2)) := (clm (acceptMatrix E)).range

private theorem projector_eq (positive : E.PosSemidef) (complement : (1-E).PosSemidef) :
    (accept E).starProjection = clm (acceptMatrix E) :=
  ((isStarProjection_iff_eq_starProjection_range.mp (projective E positive complement)).2).symm

private theorem sqrt_star (A : Operator d) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (CFC.sqrt_nonneg A).posSemidef.1

private theorem blank_compress (positive : E.PosSemidef) :
    (blank d)ᴴ * acceptMatrix E * blank d = E := by
  calc
    _ = (read E * blank d)ᴴ * (read E * blank d) := by
      simp [acceptMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [read_blank, sqrt_star, ← sq, CFC.sq_sqrt E positive.nonneg]

/-- Compressing the orthogonal acceptance projection recovers the original
effect as an operator. -/
theorem compressed (positive : E.PosSemidef) (complement : (1-E).PosSemidef) :
    QuantumRewinding.compressedEffect (lift d) (accept E).starProjection = clm E := by
  rw [QuantumRewinding.compressedEffect, projector_eq E positive complement]
  change (clm (blank d)).adjoint ∘L clm (acceptMatrix E) ∘L clm (blank d) = clm E
  rw [← clm_adjoint, ← clm_mul, ← clm_mul, ← Matrix.mul_assoc, blank_compress E positive]

private theorem norm_clm_sq {e : ℕ} (A : Rect d e) (v : OpeningSpace d) :
    ‖clm A v‖ ^ 2 = (⟪v, clm (Aᴴ*A) v⟫_ℂ).re := by
  rw [(clm A).apply_norm_sq_eq_inner_adjoint_left, ← clm_adjoint, ← clm_mul, inner_re_symm]
  rfl

/-- The accepting Born probability after dilation is exactly the original
effect evaluated on the input vector. No normalization is needed. -/
theorem norm_sq_starProjection (positive : E.PosSemidef) (complement : (1-E).PosSemidef)
    (v : OpeningSpace d) : ‖(accept E).starProjection (lift d v)‖ ^ 2 = (⟪v, clm E v⟫_ℂ).re := by
  rw [projector_eq E positive complement]
  change ‖clm (acceptMatrix E) (clm (blank d) v)‖ ^ 2 = _
  rw [← ContinuousLinearMap.comp_apply, ← clm_mul, norm_clm_sq, Matrix.conjTranspose_mul, acceptMatrix_star]
  have gram : (blank d)ᴴ * acceptMatrix E * (acceptMatrix E * blank d) = E := by
    calc
      _ = (blank d)ᴴ * (acceptMatrix E * acceptMatrix E) * blank d := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [acceptMatrix_sq E positive complement, blank_compress E positive]
  rw [gram]

theorem extend_posSemidef (r : ℕ) {A : Operator d} (positive : A.PosSemidef) :
    (extend r A).PosSemidef := (positive.kronecker Matrix.PosSemidef.one).submatrix _

theorem extend_one_sub (r : ℕ) (A : Operator d) : extend r (1-A) = 1-extend r A := by
  rw [← extend_one d r]
  ext i j : 1
  simp only [RewindCircuit.extend, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

theorem extend_complement_posSemidef (r : ℕ) {A : Operator d} (complement : (1-A).PosSemidef) :
    (1-extend r A).PosSemidef := by
  rw [← extend_one_sub]
  exact extend_posSemidef r complement

end
end OwfCommit.OpeningEffectDilation
