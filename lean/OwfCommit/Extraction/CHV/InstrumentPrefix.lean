import OwfCommit.Quantum.InstrumentDilation
import OwfCommit.Recording.HeavySources.ParentInstrument

/-! Run a dependent measured history coherently. A step keeps the previous
outcome and its Kraus label, applies the next primitive on the sender
register, and writes its own fresh record. -/
namespace OwfCommit.CHVInstrumentPrefix

open ClassicalInteraction Matrix InstrumentDilation
open scoped Classical Kronecker
noncomputable section

variable {d : ℕ} {H : Type} [Fintype H] {O : H → Type} [∀ h, Fintype (O h)]
  (I : Instrument H d) (next : ∀ h, Instrument (O h) d)

private abbrev Labels (q : Σ h, O h) := Fin (I.rank q.1) × Fin ((next q.1).rank q.2)

/-- The two primitive Kraus matrices in physical chronological order. -/
def path (q : Σ h, O h) (i : Fin (I.rank q.1)) (j : Fin ((next q.1).rank q.2)) :
    Operator d :=
  (next q.1).kraus q.2 j * I.kraus q.1 i

private theorem sum_paths (q : Σ h, O h) {M : Type} [AddCommMonoid M]
    (f : Fin (I.rank q.1) → Fin ((next q.1).rank q.2) → M) :
    (∑ k : Fin (I.rank q.1 * (next q.1).rank q.2),
      f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) = ∑ i, ∑ j, f i j := by
  rw [← (finProdFinEquiv : Labels I next q ≃ Fin _).sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

/-- A primitive selected by a previous outcome, retaining both outcomes.
Unlike ordinary instrument composition this reports the full history. -/
def retain : Instrument (Σ h, O h) d where
  rank q := I.rank q.1 * (next q.1).rank q.2
  kraus q k := path I next q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  complete := by
    simp_rw [sum_paths I next _ (fun i j => (path I next _ i j)ᴴ * path I next _ i j)]
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ h, ∑ i : Fin (I.rank h), (I.kraus h i)ᴴ *
          (∑ o, ∑ j, ((next h).kraus o j)ᴴ * (next h).kraus o j) * I.kraus h i := by
        refine Finset.sum_congr rfl fun h _ => ?_
        calc
          _ = ∑ i : Fin (I.rank h), ∑ o : O h,
              ∑ j : Fin ((next h).rank o), (path I next ⟨h,o⟩ i j)ᴴ * path I next ⟨h,o⟩ i j :=
            Finset.sum_comm
          _ = _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [path, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp only [Instrument.complete, Matrix.mul_one, I.complete]

private theorem lift_path {r : ℕ} (q : Σ h, O h) (i : Fin (I.rank q.1))
    (j : Fin ((next q.1).rank q.2)) :
    extendReference d r (path I next q i j) =
      extendReference d r ((next q.1).kraus q.2 j) * extendReference d r (I.kraus q.1 i) := by
  change (_ * _) ⊗ₖ (1 : Operator r) = (_ ⊗ₖ (1 : Operator r)) * (_ ⊗ₖ (1 : Operator r))
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The native history branch, including any untouched reference. -/
theorem retain_branch {r : ℕ} (q : Σ h, O h) (ρ : JointOperator d r) :
    (retain I next).branch q ρ = (next q.1).branch q.2 (I.branch q.1 ρ) := by
  let K := fun i j => extendReference d r (path I next q i j)
  change (∑ k : Fin (I.rank q.1 * (next q.1).rank q.2),
    K (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 *
      ρ * (K (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)ᴴ) = _
  rw [sum_paths I next q (fun i j => K i j * ρ * (K i j)ᴴ), Finset.sum_comm]
  simp only [K, Instrument.branch, lift_path, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A fresh primitive record is allocated for the outcome of the first
stage. The unused blank branch has a one-dimensional fresh register. -/
def Fresh : Record I → Type
  | none => Unit
  | some e => Record (next e.1)

instance freshFintype (e : Record I) : Fintype (Fresh I next e) := by
  cases e
  · change Fintype Unit
    infer_instance
  · change Fintype (Record _)
    infer_instance

abbrev FirstBasis := Fin d × Record I
abbrev JointBasis := Σ e : Record I, Fin d × Fresh I next e

/-- Primitive initialized dilation at one existing record. -/
def localStep (e : Record I) : Matrix (Fin d × Fresh I next e) (Fin d) ℂ :=
  match e with
  | none => fun u j => (1 : Operator d) u.1 j
  | some p => (embed (next p.1)).submatrix (coordinate (next p.1)) id

theorem initialized (h : H) (i : Fin (I.rank h))
    (U : unitaryGroup (Fin (d * workspace (next h))) ℂ)
    (correct : (U : Operator (d * workspace (next h))) * zeroEmbedding d (blank (next h)) =
      embed (next h)) :
    localStep I next (some ⟨h,i⟩) =
      ((U : Operator (d * workspace (next h))) * zeroEmbedding d (blank (next h))).submatrix
        (coordinate (next h)) id := by
  rw [correct]
  rfl

private theorem local_isometry (e : Record I) :
    (localStep I next e)ᴴ * localStep I next e = 1 := by
  ext i j : 1
  cases e with
  | none =>
    change (∑ p : Fin d × Unit, star ((1 : Operator d) p.1 i) * (1 : Operator d) p.1 j) = _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun (by simp : (1 : Operator d)ᴴ * 1 = 1) i) j
  | some p =>
    let J := next p.1
    change (∑ z : Fin d × Record J, star (embed J (coordinate J z) i) * embed J (coordinate J z) j) = _
    rw [(coordinate J).sum_comp (fun z => star (embed J z i) * embed J z j)]
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun (embed_isometry J) i) j

/-- The first primitive in its native data-and-record coordinates. -/
def first : Matrix (FirstBasis I) (Fin d) ℂ := (embed I).submatrix (coordinate I) id

/-- Run the next initialized primitive controlled by the retained
record. The control is preserved, including its hidden Kraus index. -/
def control : Matrix (JointBasis I next) (FirstBasis I) ℂ := fun row col =>
  if row.1 = col.2 then localStep I next row.1 row.2 col.1 else 0

theorem control_isometry : (control I next)ᴴ * control I next = 1 := by
  ext ⟨u,a⟩ ⟨v,b⟩ : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma]
  by_cases same : a = b
  · subst b
    have one (e : Record I) : (∑ p : Fin d × Fresh I next e,
        star (control I next ⟨e,p⟩ (u,a)) * control I next ⟨e,p⟩ (v,a)) =
        if e = a then (1 : Operator d) u v else 0 := by
      by_cases eq : e = a
      · subst e
        simpa only [control, ite_true, Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrFun (congrFun (local_isometry I next a) u) v
      · simp [control, eq]
    simp_rw [one]
    simp [Matrix.one_apply]
  · have zero (e : Record I) : (∑ p : Fin d × Fresh I next e,
        star (control I next ⟨e,p⟩ (u,a)) * control I next ⟨e,p⟩ (v,b)) = 0 := by
      by_cases eq : e = a
      · subst e
        simp [control, same]
      · simp [control, eq]
    simp_rw [zero]
    simp [same]

/-- One coherent two-stage evolution on the owned register. -/
def forward : Matrix (JointBasis I next) (Fin d) ℂ := control I next * first I

theorem first_isometry : (first I)ᴴ * first I = 1 := by
  ext i j : 1
  change (∑ z : Fin d × Record I, star (embed I (coordinate I z) i) * embed I (coordinate I z) j) = _
  rw [(coordinate I).sum_comp (fun z => star (embed I z i) * embed I z j)]
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
    congrFun (congrFun (embed_isometry I) i) j

theorem forward_isometry : (forward I next)ᴴ * forward I next = 1 := by
  unfold forward
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (first I)ᴴ * ((control I next)ᴴ * control I next) * first I := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [control_isometry, Matrix.mul_one, first_isometry]

theorem forward_apply (e : Record I) (row : Fin d × Fresh I next e) (j : Fin d) :
    forward I next ⟨e,row⟩ j = ∑ k : Fin d, localStep I next e row k * first I (k,e) j := by
  rw [forward, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [control, ite_mul, zero_mul]
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp only [ite_true]
  · intro q _ ne
    simp only [ite_eq_right (Ne.symm ne)]

/-- The coherent basis row carrying both outcomes and both Kraus labels. -/
def row (q : Σ h, O h) (i : Fin (I.rank q.1)) (j : Fin ((next q.1).rank q.2)) (u : Fin d) :
    JointBasis I next :=
  ⟨some ⟨q.1,i⟩, u, some ⟨q.2,j⟩⟩

@[simp] theorem forward_row (q : Σ h, O h) (i : Fin (I.rank q.1))
    (j : Fin ((next q.1).rank q.2)) (u v : Fin d) :
    forward I next (row I next q i j u) v = path I next q i j u v := by
  rw [row, forward_apply, path, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg₂ (· * ·) (embed_coordinate (next q.1) u k (some ⟨q.2,j⟩))
    (embed_coordinate I k v (some ⟨q.1,i⟩))

/-- Evolve the native joint density with both histories retained. The
operator acts as the identity on the inaccessible reference. -/
def evolve {r : ℕ} (ρ : JointOperator d r) :
    Matrix (JointBasis I next × Fin r) (JointBasis I next × Fin r) ℂ :=
  let K := forward I next ⊗ₖ (1 : Operator r)
  K * ρ * Kᴴ

/-- Apply the first primitive, retain its workspace, then apply the
controlled second primitive. Each acts trivially on the reference. -/
theorem evolve_sequential {r : ℕ} (ρ : JointOperator d r) :
    let A := first I ⊗ₖ (1 : Operator r)
    let B := control I next ⊗ₖ (1 : Operator r)
    evolve I next ρ = B * (A * ρ * Aᴴ) * Bᴴ := by
  dsimp only [evolve, forward]
  rw [show (control I next * first I) ⊗ₖ (1 : Operator r) =
    (control I next ⊗ₖ (1 : Operator r)) * (first I ⊗ₖ (1 : Operator r)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Fine blocks retain the interference between different Kraus
records. This equation also permits different outcomes on the two sides. -/
theorem evolve_block {r : ℕ} (ρ : JointOperator d r) (q q' : Σ h, O h)
    (i : Fin (I.rank q.1)) (j : Fin ((next q.1).rank q.2))
    (i' : Fin (I.rank q'.1)) (j' : Fin ((next q'.1).rank q'.2)) :
    (evolve I next ρ).submatrix (fun p => (row I next q i j p.1,p.2))
      (fun p => (row I next q' i' j' p.1,p.2)) =
    extendReference d r (path I next q i j) * ρ *
      (extendReference d r (path I next q' i' j'))ᴴ := by
  have slice (p : Σ h, O h) (a : Fin (I.rank p.1)) (b : Fin ((next p.1).rank p.2))
      (x y : Fin d × Fin r) :
      (forward I next ⊗ₖ (1 : Operator r)) (row I next p a b x.1,x.2) y =
        extendReference d r (path I next p a b) x y := by
    change forward I next (row I next p a b x.1) y.1 * (1 : Operator r) x.2 y.2 =
      path I next p a b x.1 y.1 * (1 : Operator r) x.2 y.2
    rw [forward_row]
  ext p q₀ : 1
  simp only [evolve, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    slice]

/-- Read the observed history and trace out only its two hidden Kraus
registers. The private data and arbitrary reference are kept. -/
def recover {r : ℕ} (q : Σ h, O h)
    (σ : Matrix (JointBasis I next × Fin r) (JointBasis I next × Fin r) ℂ) : JointOperator d r :=
  ∑ i, ∑ j, σ.submatrix (fun p => (row I next q i j p.1,p.2))
    (fun p => (row I next q i j p.1,p.2))

theorem recover_evolve {r : ℕ} (ρ : JointOperator d r) (q : Σ h, O h) :
    recover I next q (evolve I next ρ) = (next q.1).branch q.2 (I.branch q.1 ρ) := by
  rw [← retain_branch I next q ρ]
  simp only [recover, evolve_block]
  unfold Instrument.branch
  exact (sum_paths I next q (fun i j =>
    extendReference d r (path I next q i j) * ρ *
      (extendReference d r (path I next q i j))ᴴ)).symm

theorem recover_trace {r : ℕ} (ρ : JointOperator d r) (q : Σ h, O h) :
    (recover I next q (evolve I next ρ)).trace = ((next q.1).branch q.2 (I.branch q.1 ρ)).trace :=
  congrArg Matrix.trace (recover_evolve I next ρ q)

/-- Match the one combined workspace with its two physical record
slots. The reserved blank has no amplitude after a forward run. -/
def recordBasis : FirstBasis (retain I next) → JointBasis I next
  | (u, none) => ⟨none,u,()⟩
  | (u, some ⟨q,k⟩) =>
    row I next q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 u

theorem forward_record (p : FirstBasis (retain I next)) (v : Fin d) :
    forward I next (recordBasis I next p) v = first (retain I next) p v := by
  obtain ⟨u,e⟩ := p
  cases e with
  | none =>
    rw [recordBasis, forward_apply]
    change (∑ k, localStep I next none (u,()) k * embed I (coordinate I (k,none)) v) =
      embed (retain I next) (coordinate (retain I next) (u,none)) v
    simp only [InstrumentDilation.embed_coordinate, mul_zero, Finset.sum_const_zero]
  | some q =>
    rcases q with ⟨q,k⟩
    rw [recordBasis, forward_row]
    exact (embed_coordinate (retain I next) u v (some ⟨q,k⟩)).symm

/-- Rows outside the combined two-record layout have zero amplitude.
In particular the fresh second workspace has no blank amplitude on a
live history. -/
theorem forward_unused (p : JointBasis I next) (v : Fin d)
    (absent : p ∉ Set.range (recordBasis I next)) : forward I next p v = 0 := by
  rcases p with ⟨e,u,fresh⟩
  cases e with
  | none =>
    change Unit at fresh
    have equal : fresh = () := Subsingleton.elim _ _
    subst fresh
    exact (absent ⟨(u,none),rfl⟩).elim
  | some a =>
    change Record (next a.1) at fresh
    cases fresh with
    | none =>
      rw [forward_apply]
      change (∑ k, embed (next a.1) (coordinate (next a.1) (u,none)) k * first I (k,some a) v) = _
      simp only [InstrumentDilation.embed_coordinate, zero_mul, Finset.sum_const_zero]
    | some b =>
      rcases a with ⟨h,i⟩
      rcases b with ⟨o,j⟩
      let k := (finProdFinEquiv (i,j) : Fin ((retain I next).rank ⟨h,o⟩))
      apply (absent ⟨(u,some ⟨⟨h,o⟩,k⟩),?_⟩).elim
      change row I next ⟨h,o⟩ (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 u = _
      rw [Equiv.symm_apply_apply]
      rfl

/-- Evolve a given physical pure input, with its existing reference.
No target-conditioned purification or new input is introduced. -/
def evolveVector {r : ℕ} (ψ : Fin d × Fin r → ℂ) : JointBasis I next × Fin r → ℂ :=
  (forward I next ⊗ₖ (1 : Operator r)).mulVec ψ

theorem evolveVector_density {r : ℕ} (ψ : Fin d × Fin r → ℂ) :
    evolve I next (vecMulVec ψ (star ψ)) =
    vecMulVec (evolveVector I next ψ) (star (evolveVector I next ψ)) := by
  rw [evolve, evolveVector, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

theorem evolveVector_row {r : ℕ} (ψ : Fin d × Fin r → ℂ) (q : Σ h, O h)
    (i : Fin (I.rank q.1)) (j : Fin ((next q.1).rank q.2)) (u : Fin d × Fin r) :
    evolveVector I next ψ (row I next q i j u.1,u.2) =
      (extendReference d r (path I next q i j)).mulVec ψ u := by
  unfold evolveVector Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun v _ => ?_
  change (forward I next (row I next q i j u.1) v.1 * (1 : Operator r) u.2 v.2) * ψ v =
    (path I next q i j u.1 v.1 * (1 : Operator r) u.2 v.2) * ψ v
  rw [forward_row]

end

section Program

open HeavyParentInstrument
noncomputable section

/-- The gate-by-gate controlled execution realizes the next step of the
existing finite native program. Iteration can reuse the native program's
retained history without changing any of its branch weights. -/
theorem program_evolve {X Y : Type} {d r : ℕ} (P : Program X d) (next : X → Program Y d)
    (q : (P.continueWith next).Path) (ρ : JointOperator d r) :
    recover P.instrument (fun h => (next (P.report h)).instrument) q
      (evolve P.instrument (fun h => (next (P.report h)).instrument) ρ) =
        (P.continueWith next).instrument.branch q ρ :=
  (recover_evolve P.instrument (fun h => (next (P.report h)).instrument) ρ q).trans
    ((keepDependent_branch P.instrument (fun h => (next (P.report h)).instrument) ρ q.1 q.2).symm)

end
end Program
end OwfCommit.CHVInstrumentPrefix
