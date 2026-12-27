import OwfCommit.Recording.SourceRootReadout
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Fresh recorder workspace

Exchange the active and spare scratch registers by a unitary. The discarded
active contents remain on the spare along with their correlations with the
data register and any untouched reference.
-/

namespace OwfCommit.RecorderFreshWorkspace

open ClassicalInteraction Matrix RecorderInstrument SourceRootReadout
open scoped Classical ComplexOrder Kronecker

noncomputable section

variable {S : Type} [Fintype S] {d r : ℕ}

abbrev Private (d : ℕ) (S : Type) := Fin d × S × S
abbrev Dirty (d : ℕ) (S : Type) (r : ℕ) := Fin d × S × Fin r
abbrev Joint (d : ℕ) (S : Type) (r : ℕ) := Private d S × Fin r

def exchange (d : ℕ) (S : Type) : Equiv.Perm (Private d S) where
  toFun p := (p.1,p.2.2,p.2.1)
  invFun p := (p.1,p.2.2,p.2.1)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv := by rintro ⟨a,b,c⟩; rfl

def swapGate (d : ℕ) (S : Type) [Fintype S] : Matrix.unitaryGroup (Private d S) ℂ :=
  ⟨(exchange d S).permMatrix ℂ, Matrix.mem_unitaryGroup_iff'.mpr (by
    change ((exchange d S).permMatrix ℂ)ᴴ * (exchange d S).permMatrix ℂ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one])⟩

def swapJoint (d : ℕ) (S : Type) [Fintype S] (r : ℕ) :
    Matrix (Joint d S r) (Joint d S r) ℂ :=
  (swapGate d S).val ⊗ₖ (1 : Operator r)

private theorem perm_entry {A : Type} [DecidableEq A] (σ : Equiv.Perm A) (p q : A) :
    σ.permMatrix ℂ p q = if σ p = q then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private def jointExchange (d : ℕ) (S : Type) (r : ℕ) : Equiv.Perm (Joint d S r) :=
  (exchange d S).prodCongr (Equiv.refl (Fin r))

private theorem swapJoint_permutation (d : ℕ) (S : Type) [Fintype S] (r : ℕ) :
    swapJoint d S r = (jointExchange d S r).permMatrix ℂ := by
  ext ⟨p,u⟩ ⟨q,v⟩ : 1
  simp only [swapJoint, swapGate, Matrix.kronecker_apply, Matrix.one_apply, jointExchange]
  by_cases h : exchange d S p = q <;> by_cases k : u = v <;> simp [h,k]

private theorem perm_conj {A : Type} [Fintype A] [DecidableEq A] (σ : Equiv.Perm A) (M : Matrix A A ℂ) :
    σ.permMatrix ℂ * M * (σ.permMatrix ℂ)ᴴ = M.submatrix σ σ := by
  ext p q : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, perm_entry, Matrix.submatrix_apply,
    ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, apply_ite (star : ℂ → ℂ), star_one,
    star_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Tensor a fresh spare containing the single computational basis value `blank`
    with a dirty, possibly entangled, state. The data and reference are unchanged. -/
def onSpare (blank : S) (ρ : Matrix (Dirty d S r) (Dirty d S r) ℂ) :
    Matrix (Joint d S r) (Joint d S r) ℂ := fun p q =>
  if p.1.2.2 = blank ∧ q.1.2.2 = blank then
    ρ (p.1.1,p.1.2.1,p.2) (q.1.1,q.1.2.1,q.2) else 0

/-- The active scratch is initialized. The dirty register is now the spare. -/
def onActive (blank : S) (ρ : Matrix (Dirty d S r) (Dirty d S r) ℂ) :
    Matrix (Joint d S r) (Joint d S r) ℂ := fun p q =>
  if p.1.2.1 = blank ∧ q.1.2.1 = blank then
    ρ (p.1.1,p.1.2.2,p.2) (q.1.1,q.1.2.2,q.2) else 0

private def spareOrder : Joint d S r ≃ Dirty d S r × S where
  toFun p := ((p.1.1,p.1.2.1,p.2),p.1.2.2)
  invFun p := ((p.1.1,p.1.2.1,p.2),p.1.2.2)
  left_inv := by rintro ⟨⟨i,a,b⟩,u⟩; rfl
  right_inv := by rintro ⟨⟨i,a,u⟩,b⟩; rfl

def blankProjector (blank : S) : Matrix S S ℂ :=
  Matrix.diagonal fun a => if a = blank then 1 else 0

omit [Fintype S] in
private theorem onSpare_tensor (blank : S) (ρ : Matrix (Dirty d S r) (Dirty d S r) ℂ) :
    onSpare blank ρ = (ρ ⊗ₖ blankProjector blank).submatrix spareOrder spareOrder := by
  ext ⟨⟨i,a,b⟩,u⟩ ⟨⟨j,c,e⟩,v⟩ : 1
  change (if b = blank ∧ e = blank then ρ (i,a,u) (j,c,v) else 0) =
    ρ (i,a,u) (j,c,v) * blankProjector blank b e
  by_cases h : b = e
  · subst e
    by_cases hb : b = blank <;> simp [blankProjector, hb]
  · have hblank : ¬ (b = blank ∧ e = blank) := fun ⟨hb,he⟩ => h (hb.trans he.symm)
    simp [blankProjector, Matrix.diagonal_apply_ne _ h, hblank]

theorem onSpare_pos (blank : S) (ρ : Matrix (Dirty d S r) (Dirty d S r) ℂ)
    (positive : ρ.PosSemidef) : (onSpare blank ρ).PosSemidef := by
  rw [onSpare_tensor]
  have fresh : (blankProjector blank).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    exact fun a => by by_cases h : a = blank <;> simp [h]
  exact (positive.kronecker fresh).submatrix spareOrder

theorem onSpare_trace (blank : S) (ρ : Matrix (Dirty d S r) (Dirty d S r) ℂ) :
    (onSpare blank ρ).trace = ρ.trace := by
  rw [onSpare_tensor]
  calc
    _ = (ρ ⊗ₖ blankProjector blank).trace :=
      spareOrder.sum_comp (fun i => (ρ ⊗ₖ blankProjector blank) i i)
    _ = _ := by
      rw [Matrix.trace_kronecker]
      have h : (blankProjector blank).trace = 1 := by
        simp [Matrix.trace, Matrix.diag, blankProjector]
      rw [h, mul_one]

/-- The swap preserves the full matrix on the data, old scratch, and reference,
    including off-diagonal entries. -/
theorem swap_initialized (blank : S) (ρ : Matrix (Dirty d S r) (Dirty d S r) ℂ) :
    swapJoint d S r * onSpare blank ρ * (swapJoint d S r)ᴴ = onActive blank ρ := by
  rw [swapJoint_permutation]
  exact perm_conj (jointExchange d S r) (onSpare blank ρ)

theorem swap_retains (blank : S) (ρ : Matrix (Dirty d S r) (Dirty d S r) ℂ)
    (u v : Fin d) (a b : S) (x y : Fin r) :
    (swapJoint d S r * onSpare blank ρ * (swapJoint d S r)ᴴ) ((u,blank,a),x) ((v,blank,b),y) =
      ρ (u,a,x) (v,b,y) := by
  simp [swap_initialized, onActive]

/-- Reduce to the data register after tracing out the old workspace and
    reference. This trace is used only for the local event calculation. -/
def dataMarginal (ρ : Matrix (Dirty d S r) (Dirty d S r) ℂ) : Operator d :=
  fun i j => ∑ a : S, ∑ u : Fin r, ρ (i,a,u) (j,a,u)

def activeMarginal (ρ : Matrix (Joint d S r) (Joint d S r) ℂ) :
    Matrix (Fin d × S) (Fin d × S) ℂ := fun p q =>
  ∑ a : S, ∑ u : Fin r, ρ ((p.1,p.2,a),u) ((q.1,q.2,a),u)

def initialized (blank : S) (ρ : Operator d) : Matrix (Fin d × S) (Fin d × S) ℂ :=
  fun p q => if p.2 = blank ∧ q.2 = blank then ρ p.1 q.1 else 0

theorem activeMarginal_swap (blank : S) (ρ : Matrix (Dirty d S r) (Dirty d S r) ℂ) :
    activeMarginal (swapJoint d S r * onSpare blank ρ * (swapJoint d S r)ᴴ) =
      initialized blank (dataMarginal ρ) := by
  rw [swap_initialized]
  ext p q : 1
  by_cases h : p.2 = blank ∧ q.2 = blank <;> simp [activeMarginal, onActive, initialized, dataMarginal, h]

section Padded

variable {Y : Type} [Fintype Y]

abbrev Scratch (I : Instrument Y d) := Option (Fin (InstrumentDilation.workspace I))

/-- Tensor-factor layout of the original direct-sum initialized sector.
    `none` is the active scratch blank. -/
def paddingLayout (I : Instrument Y d) : Fin d × Scratch I ≃ Fin (Padded I) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm _ (PUnit : Type)))).trans
    ((Equiv.prodSumDistrib _ _ _).trans
      ((Equiv.sumCongr (Equiv.prodPUnit _) finProdFinEquiv).trans finSumFinEquiv))

@[simp] theorem paddingLayout_blank (I : Instrument Y d) (i : Fin d) :
    paddingLayout I (i,none) = finSumFinEquiv (.inl i) := rfl

@[simp] theorem paddingLayout_live (I : Instrument Y d) (i : Fin d) (a : Fin (InstrumentDilation.workspace I)) :
    paddingLayout I (i,some a) = finSumFinEquiv (.inr (finProdFinEquiv (i,a))) := rfl

theorem paddedInput_layout (I : Instrument Y d) (i j : Fin d) (a : Scratch I) :
    paddedInput I (paddingLayout I (i,a)) j = if a = none then (1 : Operator d) i j else 0 := by
  cases a <;> simp [paddedInput]

theorem initialBlock_layout (I : Instrument Y d) (ρ : Operator d) :
    (initialBlock I ρ).submatrix (paddingLayout I) (paddingLayout I) = initialized none ρ := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  simp only [Matrix.submatrix_apply, initialBlock, initialized, Matrix.mul_apply,
    Matrix.conjTranspose_apply, paddedInput_layout]
  cases a <;> cases b <;>
    simp [Matrix.one_apply, ite_mul, mul_ite]

/-- In the native padded layout the swap realizes exactly the input block
    consumed by the common lookahead gate. The displaced registers still
    have the full joint state certified by `swap_retains`. -/
theorem activeMarginal_padded (I : Instrument Y d)
    (ρ : Matrix (Dirty d (Scratch I) r) (Dirty d (Scratch I) r) ℂ) :
    (activeMarginal (swapJoint d (Scratch I) r * onSpare none ρ * (swapJoint d (Scratch I) r)ᴴ)).submatrix
      (paddingLayout I).symm (paddingLayout I).symm = initialBlock I (dataMarginal ρ) := by
  rw [activeMarginal_swap, ← initialBlock_layout I, Matrix.submatrix_submatrix]
  simp

/-- The spectator of the initialized active workspace consists of the
    displaced scratch and the original reference. -/
abbrev Spectator (I : Instrument Y d) (r : ℕ) := Fintype.card (Scratch I) * r

private def activeSpectatorEquiv (I : Instrument Y d) (r : ℕ) :
    Joint d (Scratch I) r ≃ (Fin d × Scratch I) × (Scratch I × Fin r) where
  toFun p := ((p.1.1,p.1.2.1),(p.1.2.2,p.2))
  invFun p := ((p.1.1,p.1.2,p.2.1),p.2.2)
  left_inv := by rintro ⟨⟨i,a,b⟩,u⟩; rfl
  right_inv := by rintro ⟨⟨i,a⟩,b,u⟩; rfl

def packedLayout (I : Instrument Y d) (r : ℕ) :
    Joint d (Scratch I) r ≃ Fin (Padded I) × Fin (Spectator I r) :=
  (activeSpectatorEquiv I r).trans (Equiv.prodCongr (paddingLayout I)
    ((Equiv.prodCongr (Fintype.equivFin (Scratch I)) (Equiv.refl (Fin r))).trans finProdFinEquiv))

def packed (I : Instrument Y d) (σ : Matrix (Joint d (Scratch I) r) (Joint d (Scratch I) r) ℂ) :
    JointOperator (Padded I) (Spectator I r) :=
  σ.submatrix (packedLayout I r).symm (packedLayout I r).symm

theorem reduced_packed (I : Instrument Y d)
    (σ : Matrix (Joint d (Scratch I) r) (Joint d (Scratch I) r) ℂ) :
    reduced (packed I σ) = (activeMarginal σ).submatrix (paddingLayout I).symm (paddingLayout I).symm := by
  let spectator : Scratch I × Fin r ≃ Fin (Spectator I r) :=
    (Equiv.prodCongr (Fintype.equivFin (Scratch I)) (Equiv.refl (Fin r))).trans finProdFinEquiv
  ext i j : 1
  simp only [reduced, Matrix.sum_apply, Matrix.submatrix_apply, packed]
  rw [← spectator.sum_comp]
  change (∑ p : Scratch I × Fin r, σ
    ((activeSpectatorEquiv I r).symm ((paddingLayout I).symm i, spectator.symm (spectator p)))
    ((activeSpectatorEquiv I r).symm ((paddingLayout I).symm j, spectator.symm (spectator p)))) = _
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rfl

theorem reduced_after_swap (I : Instrument Y d)
    (ρ : Matrix (Dirty d (Scratch I) r) (Dirty d (Scratch I) r) ℂ) :
    reduced (packed I (swapJoint d (Scratch I) r * onSpare none ρ * (swapJoint d (Scratch I) r)ᴴ)) =
      initialBlock I (dataMarginal ρ) := by
  rw [reduced_packed, activeMarginal_padded]

/-- The successful estimate branch on the initialized active register now
    follows from a local Kraus intertwining. The old workspace is retained
    in the spectator rather than erased or postselected. -/
theorem branch_after_swap {O : Type} [Fintype O] (I : Instrument Y d) (E : Instrument O d)
    (F : Instrument O (Padded I)) (y : O)
    (ρ : Matrix (Dirty d (Scratch I) r) (Dirty d (Scratch I) r) ℂ)
    (index : Fin (E.rank y) ≃ Fin (F.rank y))
    (gate : ∀ k, F.kraus y (index k) * paddedInput I = paddedInput I * E.kraus y k) :
    branchOperator F y
      (reduced (packed I (swapJoint d (Scratch I) r * onSpare none ρ * (swapJoint d (Scratch I) r)ᴴ))) =
      initialBlock I (branchOperator E y (dataMarginal ρ)) := by
  exact (congrArg (branchOperator F y) (reduced_after_swap I ρ)).trans
    (branchOperator_initialized I E F y (dataMarginal ρ) index gate)

/-- An operation on the data, tensored with the identity on the new scratch. -/
def onData (I : Instrument Y d) : Operator d →ₗ[ℂ] Operator (Padded I) :=
  (Matrix.reindexLinearEquiv ℂ ℂ (paddingLayout I) (paddingLayout I)).toLinearMap.comp
    (Matrix.kroneckerBilinear.flip (1 : Matrix (Scratch I) (Scratch I) ℂ))

private theorem onData_adjoint (I : Instrument Y d) (K : Operator d) :
    onData I Kᴴ = (onData I K)ᴴ := by
  change Matrix.reindex (paddingLayout I) (paddingLayout I) (Kᴴ ⊗ₖ (1 : Matrix (Scratch I) (Scratch I) ℂ)) =
    (Matrix.reindex (paddingLayout I) (paddingLayout I) (K ⊗ₖ (1 : Matrix (Scratch I) (Scratch I) ℂ)))ᴴ
  rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

private theorem onData_mul (I : Instrument Y d) (K L : Operator d) :
    onData I (K * L) = onData I K * onData I L := by
  let e := paddingLayout I
  let one : Matrix (Scratch I) (Scratch I) ℂ := 1
  change Matrix.reindex e e ((K * L) ⊗ₖ one) = Matrix.reindex e e (K ⊗ₖ one) * Matrix.reindex e e (L ⊗ₖ one)
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]
  simp [one]

private theorem onData_one (I : Instrument Y d) : onData I (1 : Operator d) = 1 := by
  change Matrix.reindex (paddingLayout I) (paddingLayout I)
    ((1 : Operator d) ⊗ₖ (1 : Matrix (Scratch I) (Scratch I) ℂ)) = 1
  rw [Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem onData_intertwines (I : Instrument Y d) (K : Operator d) :
    onData I K * paddedInput I = paddedInput I * K := by
  have entry (a b : Fin d) (i j : Scratch I) :
      onData I K (paddingLayout I (a,i)) (paddingLayout I (b,j)) =
        K a b * (1 : Matrix (Scratch I) (Scratch I) ℂ) i j := by
    change ((K ⊗ₖ (1 : Matrix (Scratch I) (Scratch I) ℂ)).submatrix
      (paddingLayout I).symm (paddingLayout I).symm) (paddingLayout I (a,i)) (paddingLayout I (b,j)) = _
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
  ext x y : 1
  obtain ⟨⟨a,i⟩,rfl⟩ := (paddingLayout I).surjective x
  rw [Matrix.mul_apply, ← (paddingLayout I).sum_comp]
  simp only [Fintype.sum_prod_type, entry, Matrix.mul_apply, paddedInput_layout]
  cases i <;> simp [Matrix.one_apply, mul_ite, ite_mul]

def estimateOnData {O : Type} [Fintype O] (I : Instrument Y d) (E : Instrument O d) :
    Instrument O (Padded I) where
  rank := E.rank
  kraus y k := onData I (E.kraus y k)
  complete := by simp only [← onData_adjoint, ← onData_mul, ← map_sum, E.complete, onData_one]

theorem estimate_after_swap {O : Type} [Fintype O] (I : Instrument Y d) (E : Instrument O d) (y : O)
    (ρ : Matrix (Dirty d (Scratch I) r) (Dirty d (Scratch I) r) ℂ) :
    branchOperator (estimateOnData I E) y
      (reduced (packed I (swapJoint d (Scratch I) r * onSpare none ρ * (swapJoint d (Scratch I) r)ᴴ))) =
      initialBlock I (branchOperator E y (dataMarginal ρ)) :=
  branch_after_swap I E (estimateOnData I E) y ρ (Equiv.refl _) (fun k => onData_intertwines I (E.kraus y k))

end Padded

end
end OwfCommit.RecorderFreshWorkspace
