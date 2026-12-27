import OwfCommit.Simulation.RewindCircuit

/-!
# Unitary dilation of a finite quantum instrument

An isometry records the public outcome and the Kraus index in a basis label. Reading the
outcome and discarding the record recovers each unnormalized branch jointly with any
reference. The unitary extension carries no gate count bound.
-/
namespace OwfCommit.InstrumentDilation

open ClassicalInteraction Matrix OutputChannel RewindCircuit
open scoped ComplexOrder InnerProductSpace Kronecker

noncomputable section

abbrev Record {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d) :=
  Option (Σ o, Fin (I.rank o))

/-- The blank environmental label is reserved for the input workspace. Every live label
    records a public outcome and the hidden Kraus index of its operation. -/
abbrev workspace {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d) := Fintype.card (Record I)

def index {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d) : Record I ≃ Fin (workspace I) :=
  Fintype.equivFin _

def coordinate {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d) :
    Fin d × Record I ≃ Fin (d * workspace I) :=
  (Equiv.prodCongr (Equiv.refl _) (index I)).trans finProdFinEquiv

/-- Store all Kraus branches coherently in distinct basis rows. -/
def embed {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d) : Rect d (d * workspace I) := fun i j =>
  let row := (coordinate I).symm i
  match row.2 with
  | none => 0
  | some record => I.kraus record.1 record.2 row.1 j

@[simp] theorem embed_coordinate {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d)
    (i j : Fin d) (record : Record I) :
    embed I (coordinate I (i, record)) j =
      match record with
      | none => 0
      | some o => I.kraus o.1 o.2 i j := by
  unfold embed
  rw [Equiv.symm_apply_apply]

theorem embed_isometry {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d) :
    (embed I)ᴴ * embed I = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply, ← (coordinate I).sum_comp]
  simp only [Matrix.conjTranspose_apply]
  let term (k : Fin d) (record : Record I) :=
    star (embed I (coordinate I (k, record)) i) * embed I (coordinate I (k, record)) j
  change (∑ p : Fin d × Record I, term p.1 p.2) = _
  rw [Fintype.sum_prod_type_right' term, Fintype.sum_option, Fintype.sum_sigma]
  simp only [term, embed_coordinate, mul_zero, Finset.sum_const_zero, zero_add]
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
    congrFun (congrFun I.complete i) j

/-- Read a public branch and discard the environment by summing equal-record slices. -/
def recover {Ω : Type} [Fintype Ω] {d r : ℕ} (I : Instrument Ω d) (o : Ω)
    (ρ : JointOperator (d * workspace I) r) : JointOperator d r :=
  ∑ j : Fin (I.rank o),
    let row (p : Fin d × Fin r) := (coordinate I (p.1, some ⟨o, j⟩), p.2)
    ρ.submatrix row row

def apply {Ω : Type} [Fintype Ω] {d r : ℕ} (I : Instrument Ω d) (ρ : JointOperator d r) :
    JointOperator (d * workspace I) r :=
  let J := embed I ⊗ₖ (1 : Operator r)
  J * ρ * Jᴴ

/-- Measuring the public outcome, dephasing the record and dropping it gives the original
    unnormalized branch on the private register and any untouched reference. -/
@[simp] theorem recover_apply {Ω : Type} [Fintype Ω] {d r : ℕ} (I : Instrument Ω d) (o : Ω)
    (ρ : JointOperator d r) : recover I o (apply I ρ) = I.branch o ρ := by
  simp only [recover, apply, Instrument.branch]
  refine Finset.sum_congr rfl fun j _ => ?_
  let row (p : Fin d × Fin r) := (coordinate I (p.1, some ⟨o, j⟩), p.2)
  let J := embed I ⊗ₖ (1 : Operator r)
  let K := I.kraus o j ⊗ₖ (1 : Operator r)
  have h (p q : Fin d × Fin r) : J (row p) q = K p q := by
    obtain ⟨i, u⟩ := p
    obtain ⟨k, v⟩ := q
    simp only [J, K, row, Matrix.kronecker_apply, embed_coordinate]
  change (J * ρ * Jᴴ).submatrix row row = K * ρ * Kᴴ
  ext p q : 1
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, h]

/-- Append the designated blank basis state to the private register. -/
def zeroEmbedding (d : ℕ) {w : ℕ} (z : Fin w) : Rect d (d*w) :=
  fun i j => if i = finProdFinEquiv (j, z) then 1 else 0

private theorem inner_column {d e : ℕ} (J : Rect d e) (i j : Fin d) :
    ⟪WithLp.toLp 2 (fun k => J k i), WithLp.toLp 2 (fun k => J k j)⟫_ℂ = (Jᴴ * J) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm (J k j) (star (J k i))

/-- Algebraically complete the initialized isometry to a dense finite unitary. This gives
    its action on the initialized columns, without asserting a gate complexity bound. -/
private theorem unitary_extension {d w : ℕ} (z : Fin w) (J : Rect d (d*w)) (hJ : Jᴴ * J = 1) :
    ∃ U : Matrix.unitaryGroup (Fin (d*w)) ℂ, (U : Operator (d*w)) * zeroEmbedding d z = J := by
  classical
  let columns (j : Fin (d*w)) : OpeningSpace (d*w) :=
    WithLp.toLp 2 (fun i => J i (finProdFinEquiv.symm j).1)
  let s : Set (Fin (d*w)) := {j | (finProdFinEquiv.symm j).2 = z}
  have hs : Orthonormal ℂ (s.domRestrict columns) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪columns i.val, columns j.val⟫_ℂ = _
    have heq : (finProdFinEquiv.symm i.val).1 = (finProdFinEquiv.symm j.val).1 ↔ i = j := by
      constructor
      · intro h
        apply Subtype.ext
        apply finProdFinEquiv.symm.injective
        exact Prod.ext h (i.property.trans j.property.symm)
      · rintro rfl
        rfl
    dsimp only [columns]
    rw [inner_column, hJ, Matrix.one_apply]
    simp only [heq]
  obtain ⟨basis, hbasis⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Operator (d*w) := fun i j => WithLp.ofLp (basis j) i
  have hU : Uᴴ * U = 1 := by
    ext i j : 1
    rw [← inner_column, Matrix.one_apply]
    exact (orthonormal_iff_ite.mp basis.orthonormal) i j
  refine ⟨⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩, ?_⟩
  ext i j : 1
  change (U * zeroEmbedding d z) i j = _
  have hentry : (U * zeroEmbedding d z) i j = U i (finProdFinEquiv (j, z)) := by
    simp [Matrix.mul_apply, zeroEmbedding, mul_ite]
  rw [hentry]
  have hcol : finProdFinEquiv (j, z) ∈ s := by
    change (finProdFinEquiv.symm (finProdFinEquiv (j, z))).2 = z
    rw [Equiv.symm_apply_apply]
  simp only [U, hbasis _ hcol, columns, WithLp.ofLp_toLp, Equiv.symm_apply_apply]

/-- Basis label reserved for the initialized workspace. -/
def blank {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d) : Fin (workspace I) :=
  index I none

def unitary {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d) :
    Matrix.unitaryGroup (Fin (d * workspace I)) ℂ :=
  (unitary_extension (blank I) (embed I) (embed_isometry I)).choose

theorem unitary_initialized {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d) :
    (unitary I : Operator (d * workspace I)) * zeroEmbedding d (blank I) = embed I :=
  (unitary_extension (blank I) (embed I) (embed_isometry I)).choose_spec

private def selected {d : ℕ} (I : Instrument Bool d) (i : Fin (d * workspace I)) : Bool :=
  match ((coordinate I).symm i).2 with
  | none => false
  | some o => o.1

/-- Supply a unitary for a matched/mismatch instrument. The coherent record holds the success
    bit for the match phase. The final channel discards the records. -/
def ofUnitary {d : ℕ} (I : Instrument Bool d)
    (U : Matrix.unitaryGroup (Fin (d * workspace I)) ℂ) : Circuit d where
  workspace := workspace I
  zero := blank I
  dilation := U
  matchFlag := selected I
  finish := discard d (workspace I)

/-- Build the circuit using a dense unitary obtained by orthonormal basis completion. -/
def circuit {d : ℕ} (I : Instrument Bool d) : Circuit d := ofUnitary I (unitary I)

private def project {d : ℕ} (I : Instrument Bool d) : Operator (d*workspace I) :=
  diagonal (fun i => if selected I i then 1 else 0)

private theorem discard_slice {d e w : ℕ} (a : Fin w) (J : Rect e (d*w)) (i : Fin d) (j : Fin e) :
    ((discard d w).kraus a * J) i j = J (finProdFinEquiv (i, a)) j := by
  rw [Matrix.mul_apply]
  change ∑ k : Fin (d*w), (if k = finProdFinEquiv (i, a) then (1 : ℂ) else 0) * J k j = _
  simp [ite_mul]

private theorem selected_slice {d : ℕ} (I : Instrument Bool d) (o : Record I) :
    (discard d (workspace I)).kraus (index I o) * (project I * embed I) =
      match o with
      | none => 0
      | some ⟨b, j⟩ => if b then I.kraus b j else 0 := by
  ext i j : 1
  rw [discard_slice]
  change (project I * embed I) (coordinate I (i, o)) j = _
  rw [project, Matrix.diagonal_mul, embed_coordinate]
  unfold selected
  rw [Equiv.symm_apply_apply]
  rcases o with _ | ⟨b, k⟩
  · simp
  · cases b <;> simp

private theorem extend_sandwich {d e r : ℕ} (K : Rect d e) (ρ : JointOperator d r) :
    extend r K * jointToOperator ρ * (extend r K)ᴴ =
      jointToOperator ((K ⊗ₖ (1 : Operator r)) * ρ * (K ⊗ₖ (1 : Operator r))ᴴ) := by
  simp only [extend, jointToOperator, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]

/-- The initialized action of a supplied unitary determines the exact matched branch on every
    private and reference state. -/
theorem ofUnitary_matchedOutput {d r : ℕ} (I : Instrument Bool d)
    (U : Matrix.unitaryGroup (Fin (d * workspace I)) ℂ)
    (hU : (U : Operator (d * workspace I)) * zeroEmbedding d (blank I) = embed I)
    (ρ : JointOperator d r) :
    (ofUnitary I U).matchedOutput (jointToOperator ρ) = jointToOperator (I.branch true ρ) := by
  let w := workspace I
  let W := project I * ((U : Operator (d*w)) * zeroEmbedding d (blank I))
  let R (a : Fin w) := extend r ((discard d w).kraus a)
  change (∑ a : Fin w, R a * (extend r W * jointToOperator ρ * (extend r W)ᴴ) * (R a)ᴴ) = _
  have hW : W = project I * embed I := by
    change project I * ((U : Operator (d*w)) * zeroEmbedding d (blank I)) = _
    rw [hU]
  rw [hW]
  let B (o : Record I) := (discard d w).kraus (index I o) * (project I * embed I)
  rw [← (index I).sum_comp]
  have h (o : Record I) :
      R (index I o) * (extend r (project I * embed I) * jointToOperator ρ *
          (extend r (project I * embed I))ᴴ) * (R (index I o))ᴴ =
        extend r (B o) * jointToOperator ρ * (extend r (B o))ᴴ := by
    simp only [R, B, extend_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  rw [Fintype.sum_option, Fintype.sum_sigma, Fintype.sum_bool]
  have hB (o : Record I) : B o = match o with
    | none => 0
    | some ⟨b, j⟩ => if b then I.kraus b j else 0 := selected_slice I o
  simp only [hB, Bool.false_eq_true, ite_true, ite_false]
  have zero : extend r (0 : Operator d) = 0 := by
    simp [extend]
  simp only [zero, Matrix.zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  ext i j : 1
  simp only [extend_sandwich]
  simp only [Instrument.branch, jointToOperator, Matrix.submatrix_apply, Matrix.sum_apply]
  rfl

/-- Exact matrix correspondence for the chosen finite dilation. -/
theorem circuit_matchedOutput {d r : ℕ} (I : Instrument Bool d) (ρ : JointOperator d r) :
    (circuit I).matchedOutput (jointToOperator ρ) = jointToOperator (I.branch true ρ) :=
  ofUnitary_matchedOutput I (unitary I) (unitary_initialized I) ρ

end
end OwfCommit.InstrumentDilation
