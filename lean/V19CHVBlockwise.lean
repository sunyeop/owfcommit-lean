import V19CHVGlobalPadding
import Mathlib.LinearAlgebra.Lagrange

/-! Exact functional calculus on arbitrary finite history sectors. The
finite real spectra admit a common interpolating polynomial, so the
matrix calculus commutes with the direct sum for every real function. -/
namespace OwfCommit.V19CHVBlockwise

open Matrix Polynomial
open scoped Classical ComplexOrder MatrixOrder Polynomial
noncomputable section

section Matrices

variable {H : Type*} [Fintype H] [DecidableEq H] {V : H → Type*}
  [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]

private abbrev Blocks := ∀ h, Matrix (V h) (V h) ℂ

private def blockAlgHom : Blocks (V := V) →ₐ[ℝ] Matrix (Σ h, V h) (Σ h, V h) ℂ where
  __ := Matrix.blockDiagonal'RingHom V ℂ
  commutes' r := by
    change blockDiagonal' (fun h => algebraMap ℝ (Matrix (V h) (V h) ℂ) r) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (blockDiagonal'_smul r (fun h => (1 : Matrix (V h) (V h) ℂ))).trans
      (congrArg (r • ·) blockDiagonal'_one)

/-- Functional calculus commutes with an arbitrary finite direct sum of
Hermitian matrices, including functions discontinuous off their spectra. -/
theorem cfc_blocks (A : Blocks (V := V)) (hA : ∀ h, (A h).IsHermitian) (g : ℝ → ℝ) :
    cfc g (blockDiagonal' A) = blockDiagonal' (fun h => cfc g (A h)) := by
  let global := (Matrix.finite_real_spectrum (A := blockDiagonal' A)).toFinset
  let sectorSpectra := fun h => (Matrix.finite_real_spectrum (A := A h)).toFinset
  let nodes := global ∪ Finset.univ.biUnion sectorSpectra
  let q : ℝ[X] := Lagrange.interpolate nodes id g
  have equal (x : ℝ) (member : x ∈ nodes) : q.eval x = g x :=
    Lagrange.eval_interpolate_at_node g (Set.injOn_id _) member
  have globalHermitian := Matrix.isHermitian_blockDiagonal'_iff.mpr hA
  have whole : cfc g (blockDiagonal' A) = Polynomial.aeval (blockDiagonal' A) q :=
    (cfc_congr' (fun x hx => (equal x (Finset.mem_union_left _
      (by simpa only [global,Set.Finite.mem_toFinset] using hx))).symm)).trans
      (cfc_polynomial q _ globalHermitian.isSelfAdjoint)
  have part (h : H) : cfc g (A h) = Polynomial.aeval (A h) q :=
    (cfc_congr' (fun x hx => (equal x (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨h,Finset.mem_univ _,
        by simpa only [sectorSpectra,Set.Finite.mem_toFinset] using hx⟩))).symm)).trans
      (cfc_polynomial q _ (hA h).isSelfAdjoint)
  rw [whole]
  simp_rw [part,← Polynomial.aeval_pi_apply]
  exact Polynomial.aeval_algHom_apply (blockAlgHom (V := V)) A q

/-- The direct sum of positive operators is positive, including singular
operators and empty sectors. -/
theorem psd_blocks (A : Blocks (V := V)) (hA : ∀ h, (A h).PosSemidef) :
    (blockDiagonal' A).PosSemidef := by
  have decomp (h : H) : (CFC.sqrt (A h))ᴴ * CFC.sqrt (A h) = A h := by
    rw [(CFC.sqrt_nonneg (A h)).posSemidef.isHermitian]
    exact CFC.sqrt_mul_sqrt_self _ (hA h).nonneg
  have factor : (blockDiagonal' (fun h => CFC.sqrt (A h)))ᴴ *
      blockDiagonal' (fun h => CFC.sqrt (A h)) = blockDiagonal' A := by
    rw [blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext decomp)
  rw [← factor]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The principal square root decomposes exactly on positive history
blocks, allowing singular blocks. -/
theorem sqrt_blocks (A : Blocks (V := V)) (hA : ∀ h, (A h).PosSemidef) :
    CFC.sqrt (blockDiagonal' A) = blockDiagonal' (fun h => CFC.sqrt (A h)) := by
  have global := psd_blocks A hA
  have root := psd_blocks (fun h => CFC.sqrt (A h)) (fun h => (CFC.sqrt_nonneg (A h)).posSemidef)
  refine (CFC.sqrt_eq_iff _ _ global.nonneg root.nonneg).mpr ?_
  rw [← blockDiagonal'_mul]
  exact congrArg blockDiagonal' (funext fun h => CFC.sqrt_mul_sqrt_self _ (hA h).nonneg)

/-- The ordinary matrix inverse decomposes when each block has an
inverse. The condition is automatic for every regularized CHV Gram. -/
theorem inv_blocks (A : Blocks (V := V)) (hA : ∀ h, IsUnit (A h)) :
    (blockDiagonal' A)⁻¹ = blockDiagonal' (fun h => (A h)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← blockDiagonal'_mul,← blockDiagonal'_one]
  exact congrArg blockDiagonal' (funext fun h =>
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA h)))

private theorem block_left_inverse {A : Blocks (V := V)} {B : Matrix (Σ h, V h) (Σ h, V h) ℂ}
    (inv : B * blockDiagonal' A = 1) (h : H) :
    B.submatrix (Sigma.mk h) (Sigma.mk h) * A h = 1 := by
  ext i j
  have entry := congrFun (congrFun inv ⟨h,i⟩) ⟨h,j⟩
  simp only [Matrix.mul_apply,Fintype.sum_sigma] at entry
  rw [Fintype.sum_eq_single h] at entry
  · simpa only [blockDiagonal'_apply_eq,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.one_apply,
      Sigma.mk.inj_iff, true_and, heq_eq_eq] using entry
  · intro z different
    apply Finset.sum_eq_zero
    intro k _
    rw [blockDiagonal'_apply_ne _ _ _ different,mul_zero]

/-- With ordinary matrix inversion, a singular component makes the
entire inverse zero. The spectral reciprocal from cfc_blocks remains
componentwise even in this case. -/
theorem inv_blocks_of_singular (A : Blocks (V := V)) (h : H) (singular : ¬ IsUnit (A h)) :
    (blockDiagonal' A)⁻¹ = 0 := by
  apply Matrix.nonsing_inv_apply_not_isUnit
  intro det
  have inv := block_left_inverse (Matrix.nonsing_inv_mul _ det) h
  exact singular ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse inv))

/-- A positive definite Gram has an invertible principal square root
on every history, so normalization is the direct sum of the local ones. -/
theorem inverseSqrt_blocks (A : Blocks (V := V)) (hA : ∀ h, (A h).PosDef) :
    (CFC.sqrt (blockDiagonal' A))⁻¹ = blockDiagonal' (fun h => (CFC.sqrt (A h))⁻¹) := by
  rw [sqrt_blocks A (fun h => (hA h).posSemidef)]
  refine inv_blocks _ (fun h => (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp ?_)
  rw [pow_two,CFC.sqrt_mul_sqrt_self _ (hA h).posSemidef.nonneg]
  exact (hA h).isUnit

end Matrices

section Intertwining

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

private theorem polynomial_intertwine {A : Matrix U U ℂ} {B : Matrix V V ℂ} {E : Matrix U V ℂ}
    (related : A * E = E * B) (p : ℝ[X]) :
    Polynomial.aeval A p * E = E * Polynomial.aeval B p := by
  have power (n : ℕ) : A^n * E = E * B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Matrix.mul_assoc,ih,← Matrix.mul_assoc,related,Matrix.mul_assoc,pow_succ']
  refine Polynomial.induction_on p (fun r => ?_) (fun p q hp hq => ?_) (fun n r _ => ?_)
  · simp only [Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  · simp only [map_add,Matrix.add_mul,Matrix.mul_add,hp,hq]
  · simp only [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,power]

/-- A rectangular intertwining of two Hermitian matrices passes to their
functional calculus without any condition on the dimension of the
spectator register or on the behavior away from the two finite spectra. -/
theorem cfc_intertwine {A : Matrix U U ℂ} {B : Matrix V V ℂ} {E : Matrix U V ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (related : A * E = E * B) (g : ℝ → ℝ) :
    cfc g A * E = E * cfc g B := by
  let nodes := (Matrix.finite_real_spectrum (A := A)).toFinset ∪
    (Matrix.finite_real_spectrum (A := B)).toFinset
  let p : ℝ[X] := Lagrange.interpolate nodes id g
  have interpolates (x : ℝ) (hx : x ∈ nodes) : p.eval x = g x :=
    Lagrange.eval_interpolate_at_node g (Set.injOn_id _) hx
  have left : cfc g A = Polynomial.aeval A p :=
    (cfc_congr' (fun x hx => (interpolates x (Finset.mem_union_left _
      (by simpa only [Set.Finite.mem_toFinset] using hx))).symm)).trans
      (cfc_polynomial p A hA.isSelfAdjoint)
  have right : cfc g B = Polynomial.aeval B p :=
    (cfc_congr' (fun x hx => (interpolates x (Finset.mem_union_right _
      (by simpa only [Set.Finite.mem_toFinset] using hx))).symm)).trans
      (cfc_polynomial p B hB.isSelfAdjoint)
  rw [left,right]
  exact polynomial_intertwine related p

theorem sqrt_intertwine {A : Matrix U U ℂ} {B : Matrix V V ℂ} {E : Matrix U V ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (related : A * E = E * B) :
    CFC.sqrt A * E = E * CFC.sqrt B := by
  rw [CFC.sqrt_eq_real_sqrt _ hA.nonneg,CFC.sqrt_eq_real_sqrt _ hB.nonneg]
  simp only [cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]
  exact cfc_intertwine hA.isHermitian hB.isHermitian related Real.sqrt

theorem inv_intertwine {A : Matrix U U ℂ} {B : Matrix V V ℂ} {E : Matrix U V ℂ}
    (hA : IsUnit A) (hB : IsUnit B) (related : A * E = E * B) :
    A⁻¹ * E = E * B⁻¹ := by
  have left := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have right := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  calc
    A⁻¹ * E = A⁻¹ * (E * B) * B⁻¹ := by rw [Matrix.mul_assoc A⁻¹,Matrix.mul_assoc E,right,Matrix.mul_one]
    _ = E * B⁻¹ := by rw [← related,← Matrix.mul_assoc A⁻¹,left,Matrix.one_mul]

theorem inverseSqrt_intertwine {A : Matrix U U ℂ} {B : Matrix V V ℂ} {E : Matrix U V ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (related : A * E = E * B) :
    (CFC.sqrt A)⁻¹ * E = E * (CFC.sqrt B)⁻¹ := by
  refine inv_intertwine ?_ ?_ (sqrt_intertwine hA.posSemidef hB.posSemidef related)
  · apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [pow_two,CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg]
    exact hA.isUnit
  · apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [pow_two,CFC.sqrt_mul_sqrt_self _ hB.posSemidef.nonneg]
    exact hB.isUnit

end Intertwining

section Registers

open V19CHVIdealStrategy

variable {H : Type} [Fintype H] [DecidableEq H] {d : H → ℕ} {total : ℕ}
  (index : Fin total ≃ Σ h, Fin (d h))

/-- Recover the declared index layout of the common register without
altering the sector basis. -/
def join (A : ∀ h, Operator (d h)) : Operator total :=
  (blockDiagonal' A).submatrix index index

private def joinHom : (∀ h, Operator (d h)) →ₐ[ℝ] Operator total :=
  (Matrix.reindexAlgEquiv ℝ ℂ index.symm).toAlgHom.comp blockAlgHom

@[simp] theorem join_one : join index (fun h => (1 : Operator (d h))) = 1 :=
  map_one (joinHom index)

@[simp] theorem join_zero : join index (fun h => (0 : Operator (d h))) = 0 :=
  map_zero (joinHom index)

theorem join_add (A B : ∀ h, Operator (d h)) :
    join index (fun h => A h + B h) = join index A + join index B :=
  map_add (joinHom index) A B

theorem join_sub (A B : ∀ h, Operator (d h)) :
    join index (fun h => A h - B h) = join index A - join index B :=
  map_sub (joinHom index) A B

theorem join_mul (A B : ∀ h, Operator (d h)) :
    join index (fun h => A h * B h) = join index A * join index B :=
  map_mul (joinHom index) A B

theorem join_sum {X : Type*} [Fintype X] (A : X → ∀ h, Operator (d h)) :
    join index (fun h => ∑ x, A x h) = ∑ x, join index (A x) := by
  rw [← show (∑ x, A x) = fun h => ∑ x, A x h from funext fun _ => Finset.sum_apply ..]
  exact map_sum (joinHom index) A Finset.univ

theorem join_smul (t : ℝ) (A : ∀ h, Operator (d h)) :
    join index (fun h => t • A h) = t • join index A :=
  map_smul (joinHom index) t A

omit [Fintype H] in
theorem join_adjoint (A : ∀ h, Operator (d h)) :
    join index (fun h => (A h)ᴴ) = (join index A)ᴴ := by
  rw [join,← blockDiagonal'_conjTranspose]
  rfl

omit [Fintype H] in
theorem join_injective : Function.Injective (join index) := by
  intro A B eq
  funext h i j
  have := congrFun (congrFun eq (index.symm ⟨h,i⟩)) (index.symm ⟨h,j⟩)
  simpa only [join,Matrix.submatrix_apply,Equiv.apply_symm_apply,blockDiagonal'_apply_eq] using this

theorem join_psd (A : ∀ h, Operator (d h)) (hA : ∀ h, (A h).PosSemidef) :
    (join index A).PosSemidef :=
  (psd_blocks A hA).submatrix index

/-- Read a single history in its original basis. -/
def sector (A : Operator total) (h : H) : Operator (d h) :=
  A.submatrix (fun i => index.symm ⟨h,i⟩) (fun i => index.symm ⟨h,i⟩)

omit [Fintype H] in
theorem join_sector (A : Operator total)
    (offDiagonal : ∀ i j, (index i).1 ≠ (index j).1 → A i j = 0) :
    join index (sector index A) = A := by
  ext i j
  obtain ⟨⟨h,i⟩,rfl⟩ := index.symm.surjective i
  obtain ⟨⟨k,j⟩,rfl⟩ := index.symm.surjective j
  by_cases same : h = k
  · subst k
    simp only [join,sector,Matrix.submatrix_apply,Equiv.apply_symm_apply,blockDiagonal'_apply_eq]
  · have off := offDiagonal (index.symm ⟨h,i⟩) (index.symm ⟨k,j⟩) (by simpa using same)
    simp only [join,Matrix.submatrix_apply,Equiv.apply_symm_apply,blockDiagonal'_apply_ne _ _ _ same,off]

theorem sqrt_join (A : ∀ h, Operator (d h)) (hA : ∀ h, (A h).PosSemidef) :
    CFC.sqrt (join index A) = join index (fun h => CFC.sqrt (A h)) := by
  refine (CFC.sqrt_eq_iff _ _ (join_psd index A hA).nonneg
    (join_psd index _ (fun h => (CFC.sqrt_nonneg (A h)).posSemidef)).nonneg).mpr ?_
  rw [← join_mul]
  apply congrArg (join index)
  funext h
  exact CFC.sqrt_mul_sqrt_self _ (hA h).nonneg

theorem inv_join (A : ∀ h, Operator (d h)) (hA : ∀ h, IsUnit (A h)) :
    (join index A)⁻¹ = join index (fun h => (A h)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← join_mul,← join_one index]
  exact congrArg (join index) (funext fun h =>
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA h)))

theorem inverseSqrt_join (A : ∀ h, Operator (d h)) (hA : ∀ h, (A h).PosDef) :
    (CFC.sqrt (join index A))⁻¹ = join index (fun h => (CFC.sqrt (A h))⁻¹) := by
  rw [sqrt_join index A (fun h => (hA h).posSemidef)]
  refine inv_join index _ (fun h => (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp ?_)
  rw [pow_two,CFC.sqrt_mul_sqrt_self _ (hA h).posSemidef.nonneg]
  exact (hA h).isUnit

/-- The successful Record operator uses the same spectral correction
separately on each history. -/
theorem record_success_join (D : ∀ h, Operator (d h)) (a : ℝ)
    (hD : ∀ h, (1 + (2*a) • D h).PosSemidef) :
    recordSuccess (join index D) a = join index (fun h => recordSuccess (D h) a) := by
  unfold recordSuccess
  rw [← join_one index,← join_smul,← join_add, sqrt_join index _ hD, ← join_sub, ← join_smul]

/-- The inverse appearing in the Fourier correction agrees with the
same correction in every sector before the Record output is decoded. -/
theorem record_correction_join (D : ∀ h, Operator (d h)) (a : ℝ)
    (hD : ∀ h, (1 + (2*a) • D h).PosSemidef) :
    ((-a) • ((1 : Operator total) + CFC.sqrt (1+(2*a) • join index D))⁻¹) *
      (Real.sqrt 2 • join index D) =
      join index (fun h =>
        ((-a) • ((1 : Operator (d h)) + CFC.sqrt (1+(2*a) • D h))⁻¹) * (Real.sqrt 2 • D h)) := by
  have global : (1 + (2*a) • join index D).PosSemidef := by
    rw [← join_one index,← join_smul,← join_add]
    exact join_psd index _ hD
  rw [record_correction _ a global,record_success_join index D a hD]
  exact congrArg (join index) (funext fun h => (record_correction _ a (hD h)).symm)

section NativeRows

open ProverInstruments V19HeavyParentInstrument

open private OwfCommit.V19CHVIdealStrategy.fineEffect OwfCommit.V19CHVIdealStrategy.stepKraus
  from V19CHVIdealStrategy

variable {w : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) total}

/-- The native fine operation gives a block for each retained history,
with the very same public Kraus labels and decoder on every history. -/
structure RowBlocks (P : Bits w → Program (Option (Bool × Q)) total) where
  kraus : ∀ (h : H) (row : Bits w) (path : (P row).Path),
    Fin ((P row).instrument.rank path) → Operator (d h)
  joined : ∀ row path i, (P row).instrument.kraus path i = join index (fun h => kraus h row path i)

/-- Off-diagonal vanishing of native Kraus entries is enough to recover
the exact history-sector implementation. -/
def RowBlocks.ofOffDiagonal (off : ∀ row path i s t, (index s).1 ≠ (index t).1 →
    (P row).instrument.kraus path i s t = 0) : RowBlocks index P where
  kraus h row path i := sector index ((P row).instrument.kraus path i) h
  joined row path i := (join_sector index _ (off row path i)).symm

variable (B : RowBlocks index P)

/-- Compress the actual program to a sector. Completeness follows from
the original instrument and injectivity of the direct sum. -/
def sectorRows (h : H) (row : Bits w) : Program (Option (Bool × Q)) (d h) where
  Path := (P row).Path
  pathFintype := (P row).pathFintype
  report := (P row).report
  instrument :=
    { rank := (P row).instrument.rank
      kraus := B.kraus h row
      complete := by
        have eq : (fun h => ∑ path : (P row).Path, ∑ i, (B.kraus h row path i)ᴴ * B.kraus h row path i) =
            fun h => (1 : Operator (d h)) := by
          apply join_injective index
          simp_rw [join_sum,join_mul,join_adjoint,← B.joined,join_one]
          exact (P row).instrument.complete
        exact congrFun eq h }

theorem effect_join (row : Bits w) (b : Bool) :
    effect P row b = join index (fun h => effect (sectorRows index B h) row b) := by
  change (∑ path : (P row).Path, if bit P row path = b then
    ∑ i, ((P row).instrument.kraus path i)ᴴ * (P row).instrument.kraus path i else 0) =
      join index (fun h => ∑ path : (P row).Path, if bit P row path = b then
        ∑ i, (B.kraus h row path i)ᴴ * B.kraus h row path i else 0)
  rw [join_sum index]
  apply Finset.sum_congr rfl
  intro path _
  by_cases accepted : bit P row path = b
  · simp only [accepted,ite_true]
    rw [join_sum index]
    apply Finset.sum_congr rfl
    intro i _
    rw [join_mul index,join_adjoint index,← B.joined]
  · simp [accepted]

theorem meanEffect_join (y : Bits (w+1)) :
    meanEffect P y = join index (fun h => meanEffect (sectorRows index B h) y) := by
  simp only [meanEffect,join_smul,join_sum,← effect_join index B]

theorem coinGram_join (η : ℝ) (y : Bits (w+1)) :
    coinGram P η y = join index (fun h => coinGram (sectorRows index B h) η y) := by
  simp only [coinGram,join_add,join_smul,join_one,← meanEffect_join index B]

theorem bias_join (y : Bits (w+1)) :
    bias P y = join index (fun h => bias (sectorRows index B h) y) := by
  simp only [bias,join_sub,join_smul,join_one,← meanEffect_join index B]

private theorem step_join (η : ℝ) (y : Bits (w+1))
    (z : Σ t : Bits w, Bool × (P t).Path) (i : Fin ((P z.1).instrument.rank z.2.2)) :
    OwfCommit.V19CHVIdealStrategy.stepKraus P η y z i =
      join index (fun h => OwfCommit.V19CHVIdealStrategy.stepKraus (sectorRows index B h) η y z i) := by
  unfold OwfCommit.V19CHVIdealStrategy.stepKraus
  have same (h : H) : bit (sectorRows index B h) z.1 z.2.2 = bit P z.1 z.2.2 := rfl
  simp only [same]
  by_cases accepted : bit P z.1 z.2.2 = xor (want y z.1) z.2.1
  · simp only [accepted,ite_true,sectorRows]
    rw [B.joined]
    exact (join_smul index _ _).symm
  · simp [accepted]

/-- Original Equation (13), path by path, on the common register. The
inverse square root leaves every history in its own regularized row. -/
theorem rewind_kraus (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Bits (w+1))
    (z : Σ t : Bits w, Bool × (P t).Path) (i : Fin ((P z.1).instrument.rank z.2.2)) :
    (rewindInstrument P η ηpos ηupper y).kraus z i =
      join index (fun h => (rewindInstrument (sectorRows index B h) η ηpos ηupper y).kraus z i) := by
  unfold rewindInstrument
  dsimp only
  rw [step_join index B,coinGram_join index B,
    inverseSqrt_join index _ (fun h => coinGram_posDef _ η ηpos ηupper y),← join_mul]

/-- Both Record outcomes decompose, including the residual square root
used by its abort branch. -/
theorem record_kraus (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)
    (z : Option (Bits (w+1))) (i : Fin 1) :
    (record P η ηpos ηupper).instrument.kraus z i =
      join index (fun h => (record (sectorRows index B h) η ηpos ηupper).instrument.kraus z i) := by
  let a := 1-2*η
  have half : 0 ≤ a := by dsimp [a]; linarith
  have one : a ≤ 1 := by dsimp [a]; linarith
  have gram (h : H) (y : Bits (w+1)) : (1+(2*a) • bias (sectorRows index B h) y).PosSemidef := by
    rw [show a = 1-2*η from rfl,← doubledGram]
    exact (coinGram_posDef _ η ηpos ηupper y).posSemidef.smul (by norm_num)
  have success (y : Bits (w+1)) :
      recordSuccess (bias P y) a = join index (fun h => recordSuccess (bias (sectorRows index B h) y) a) := by
    rw [bias_join index B,record_success_join index _ _ (fun h => gram h y)]
  cases z with
  | some y => exact success y
  | none =>
    let W := fun h y => recordSuccess (bias (sectorRows index B h) y) a
    change CFC.sqrt (1 - ∑ y, (recordSuccess (bias P y) a)ᴴ * recordSuccess (bias P y) a) =
      join index (fun h => CFC.sqrt (1 - ∑ y, (W h y)ᴴ * W h y))
    simp_rw [success,← join_adjoint,← join_mul]
    rw [← join_sum,← join_one index,← join_sub]
    exact sqrt_join index _ (fun h => record_residual_pos _ a half one (gram h) (bias_parseval_le _))

/-- A successful Record followed by its conditional Rewind remains the
ordered product of the two local operations on each retained history. -/
theorem record_then_rewind (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Bits (w+1))
    (z : Σ t : Bits w, Bool × (P t).Path) (i : Fin ((P z.1).instrument.rank z.2.2)) (j : Fin 1) :
    (rewindInstrument P η ηpos ηupper y).kraus z i *
      (record P η ηpos ηupper).instrument.kraus (some y) j =
    join index (fun h => (rewindInstrument (sectorRows index B h) η ηpos ηupper y).kraus z i *
      (record (sectorRows index B h) η ηpos ηupper).instrument.kraus (some y) j) := by
  rw [rewind_kraus index B,record_kraus index B,← join_mul]

end NativeRows
end Registers

section FullWorkspace

open V19HeavyParentInstrument

variable {H : Type} [Fintype H] [DecidableEq H] {d : H → ℕ}
  {w memory : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) memory)
  (index : Fin (V19CHVFullSpaceNode.dim P) ≃ Σ h, Fin (d h))

/-- On the full retained row workspace, the actual record selectors are
diagonal. A history-preserving full row unitary therefore certifies the
original coarse and fine operations in the same layout. -/
def fullSpaceRows (gate : ∀ (row : Bits w) s t, (index s).1 ≠ (index t).1 →
    V19CHVFullSpaceNode.gate P row s t = 0) :
    RowBlocks index (V19CHVFullSpaceNode.rows P) := by
  apply RowBlocks.ofOffDiagonal
  intro row path i s t different
  change (V19CHVFullSpaceNode.select P path * V19CHVFullSpaceNode.gate P row) s t = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro v _
  by_cases equal : s = v
  · subst v
    rw [gate row s t different,mul_zero]
  · simp [V19CHVFullSpaceNode.select,Matrix.diagonal_apply_ne _ equal]

end FullWorkspace

section PaddedWorkspace

open V19CHVGlobalPadding V19HeavyParentInstrument
attribute [local instance] V19CHVGlobalPadding.nodeFintype
open private OwfCommit.V19CHVGlobalPadding.inputBlock from V19CHVGlobalPadding
open private OwfCommit.V19CHVQueryExecution.include_isometry from V19CHVQueryExecution

variable {memory : ℕ} {Q : Type}
  (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) memory)
  {r k p : ℕ} {q : Q} (node : Node P r k p q)
  (row : Bits (location P r k p q node).width)
  (rest : Rest (Slot P r k p q) (depth P node))

private abbrev globalGate := nativeGate P r k p q node row
private abbrev localGate := V19CHVFullSpaceNode.gate (nodeRows P node) row
private abbrev insertion := nativeInjection P r k p q node rest

/-- The inverse unitary in the padded global row restricts on the same
entire active space as the forward native unitary. -/
theorem nativeGate_adjoint_injection :
    (globalGate P node row)ᴴ * insertion P node rest =
      insertion P node rest * (localGate P node row)ᴴ := by
  let G := globalGate P node row
  let U := localGate P node row
  let E := insertion P node rest
  have forward : G * E = E * U := nativeGate_injection P r k p q node row rest
  have global : Gᴴ * G = 1 := nativeGate_gram P r k p q node row
  have native : U * Uᴴ = 1 := V19CHVFullSpaceNode.gate_cogram _ row
  change Gᴴ * E = E * Uᴴ
  calc
    _ = Gᴴ * (E * U) * Uᴴ := by rw [Matrix.mul_assoc Gᴴ,Matrix.mul_assoc E,native,Matrix.mul_one]
    _ = _ := by rw [← forward,← Matrix.mul_assoc Gᴴ,global,Matrix.one_mul]

/-- The pullback of the chosen padded read acts on a fixed spectator
sector as the original full-workspace pullback. The read itself is
required to agree under that same insertion. -/
theorem nativeGate_effect_injection
    (R : Matrix (Global P r k p q) (Global P r k p q) ℂ)
    (T : Operator (V19CHVFullSpaceNode.dim (nodeRows P node)))
    (read : R * insertion P node rest = insertion P node rest * T) :
    ((globalGate P node row)ᴴ * R * globalGate P node row) * insertion P node rest =
      insertion P node rest * ((localGate P node row)ᴴ * T * localGate P node row) := by
  let G := globalGate P node row
  let U := localGate P node row
  let E := insertion P node rest
  have forward : G * E = E * U := nativeGate_injection P r k p q node row rest
  have reverse : Gᴴ * E = E * Uᴴ := nativeGate_adjoint_injection P node row rest
  have reads : R * E = E * T := read
  change (Gᴴ * R * G) * E = E * (Uᴴ * T * U)
  calc
    _ = Gᴴ * (R * (G * E)) := by simp only [Matrix.mul_assoc]
    _ = Gᴴ * ((R * E) * U) := by rw [forward,Matrix.mul_assoc R]
    _ = (Gᴴ * E) * (T * U) := by rw [reads]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [reverse]; simp only [Matrix.mul_assoc]

/-- Spectral operations on the pulled-back padded read restrict to
the actual native operation on each fixed spectator configuration. -/
theorem nativeGate_spectral_effect
    (R : Matrix (Global P r k p q) (Global P r k p q) ℂ)
    (T : Operator (V19CHVFullSpaceNode.dim (nodeRows P node)))
    (hR : R.PosSemidef) (hT : T.PosSemidef)
    (read : R * insertion P node rest = insertion P node rest * T) (g : ℝ → ℝ) :
    cfc g ((globalGate P node row)ᴴ * R * globalGate P node row) * insertion P node rest =
      insertion P node rest * cfc g ((localGate P node row)ᴴ * T * localGate P node row) :=
  cfc_intertwine (hR.conjTranspose_mul_mul_same _).isHermitian (hT.conjTranspose_mul_mul_same _).isHermitian
    (nativeGate_effect_injection P node row rest R T read) g

/-- Read the native active coordinates in the actual common bank, with
the added padding coordinates contributing zero to this effect. -/
def paddedRead (T : Operator (V19CHVFullSpaceNode.dim (nodeRows P node))) :
    Matrix (Global P r k p q) (Global P r k p q) ℂ :=
  let E := OwfCommit.V19CHVGlobalPadding.inputBlock P r k p q node
  lift (Slot P r k p q) (depth P node) (E * T * Eᴴ)

theorem paddedRead_injection (T : Operator (V19CHVFullSpaceNode.dim (nodeRows P node))) :
    paddedRead P node T * insertion P node rest = insertion P node rest * T := by
  let E := OwfCommit.V19CHVGlobalPadding.inputBlock P r k p q node
  have iso : Eᴴ * E = 1 :=
    OwfCommit.V19CHVQueryExecution.include_isometry (activeEmbedding P r k p q node)
  simp only [paddedRead,nativeInjection]
  change lift _ _ (E * T * Eᴴ) * (inject _ _ rest * E) = (inject _ _ rest * E) * T
  rw [← Matrix.mul_assoc,lift_inject,Matrix.mul_assoc (inject _ _ rest),
    Matrix.mul_assoc (E * T),iso,Matrix.mul_one,Matrix.mul_assoc]

theorem paddedRead_psd (T : Operator (V19CHVFullSpaceNode.dim (nodeRows P node))) (hT : T.PosSemidef) :
    (paddedRead P node T).PosSemidef := by
  let E := OwfCommit.V19CHVGlobalPadding.inputBlock P r k p q node
  let W := Slot P r k p q
  let active := depth P node
  let K := E * T * Eᴴ
  have hK : K.PosSemidef := by
    simpa only [K,Matrix.conjTranspose_conjTranspose] using hT.conjTranspose_mul_mul_same Eᴴ
  let B := CFC.sqrt K
  have factor : Bᴴ * B = K := by
    rw [(CFC.sqrt_nonneg K).posSemidef.isHermitian]
    exact CFC.sqrt_mul_sqrt_self _ hK.nonneg
  change (lift W active K).PosSemidef
  rw [← factor,lift_mul,← lift_adjoint]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The actual padded gate and its native read induce the same
spectral action on all inserted states, including nonblank active
states and all fixed spectator configurations. -/
theorem padded_spectral_effect (T : Operator (V19CHVFullSpaceNode.dim (nodeRows P node)))
    (hT : T.PosSemidef) (g : ℝ → ℝ) :
    cfc g ((globalGate P node row)ᴴ * paddedRead P node T * globalGate P node row) * insertion P node rest =
      insertion P node rest * cfc g ((localGate P node row)ᴴ * T * localGate P node row) :=
  nativeGate_spectral_effect P node row rest _ T (paddedRead_psd P node T hT) hT
    (paddedRead_injection P node rest T) g

end PaddedWorkspace
end
end OwfCommit.V19CHVBlockwise
