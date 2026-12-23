import V19TerminalWorkspace
import V19HeavyCyclicOperations

/-! A direct sum of source coarse reads over the sectors of an inner bank.
The output of the original coherent read remains in the physical record. -/
namespace OwfCommit.V19RootLookaheadSectorDilation

open ClassicalInteraction Matrix ProverInstruments SourceRootReadout SourceStopExecution
open scoped Classical Kronecker InnerProductSpace
noncomputable section

private def labelProjector {X : Type} {d : ℕ} (label : Fin d → X) (x : X) : Operator d :=
  EdgeDephasing.selectionProjector fun i => decide (label i = x)

private theorem labelProjector_adj {X : Type} {d : ℕ} (label : Fin d → X) (x : X) :
    (labelProjector label x)ᴴ = labelProjector label x := by
  simp [labelProjector, EdgeDephasing.selectionProjector]

private theorem labelProjector_sq {X : Type} {d : ℕ} (label : Fin d → X) (x : X) :
    labelProjector label x * labelProjector label x = labelProjector label x := by
  simp [labelProjector, EdgeDephasing.selectionProjector, Matrix.diagonal_mul_diagonal]

private theorem sum_labelProjector {X : Type} [Fintype X] {d : ℕ} (label : Fin d → X) :
    ∑ x, labelProjector label x = 1 := by
  ext i j : 1
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst j
    simp [labelProjector, EdgeDephasing.selectionProjector]
  · simp [labelProjector, EdgeDephasing.selectionProjector, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

section Sector

variable {X : Type} [Fintype X] {d m sectors : ℕ}
  (I : V19ReadInstrument.Read X d m) (sector : Fin d → Fin sectors) (reset : Fin sectors → Fin d)

/-- The basis test for a fixed joint assignment of root bank values. -/
def sectorProjector (b : Fin sectors) : Operator d :=
  labelProjector sector b

local notation "S" => sectorProjector sector

private theorem sector_orthogonal {a b : Fin sectors} (different : a ≠ b) :
    S a * S b = 0 := by
  rw [sectorProjector, sectorProjector, labelProjector, labelProjector,
    EdgeDephasing.selectionProjector, EdgeDephasing.selectionProjector, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_zero]
  congr 1
  funext i
  by_cases hi : sector i = a
  · simp [hi, different]
  · simp [hi]

def pathIndex (b : Fin sectors) : Fin (I.size * m) ↪ Fin (sectors * (I.size * m)) :=
  ⟨fun k => finProdFinEquiv (b,k), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩

private def sectorKraus (x : X) (p : Fin sectors × Fin (I.size * m)) : Operator d :=
  (I.asInstrument (reset p.1)).kraus x p.2 * S p.1

/-- Re-encode each original output coordinate into an ancilla of its input sector. -/
def padded : Instrument X d where
  rank _ := sectors * (I.size * m)
  kraus x j := sectorKraus I sector reset x (finProdFinEquiv.symm j)
  complete := by
    change ∑ x : X, ∑ j : Fin (sectors * (I.size * m)),
      (sectorKraus I sector reset x (finProdFinEquiv.symm j))ᴴ *
        sectorKraus I sector reset x (finProdFinEquiv.symm j) = 1
    have reindex (x : X) :
        (∑ j : Fin (sectors * (I.size * m)),
          (sectorKraus I sector reset x (finProdFinEquiv.symm j))ᴴ *
            sectorKraus I sector reset x (finProdFinEquiv.symm j)) =
        ∑ b : Fin sectors, ∑ k : Fin (I.size * m),
          (sectorKraus I sector reset x (b,k))ᴴ * sectorKraus I sector reset x (b,k) := by
      rw [← (finProdFinEquiv : Fin sectors × Fin (I.size * m) ≃ _).sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    simp_rw [reindex]
    rw [Finset.sum_comm]
    simp only [sectorKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc
      _ = ∑ b : Fin sectors, (S b)ᴴ *
          (∑ x, ∑ k : Fin (I.size * m), ((I.asInstrument (reset b)).kraus x k)ᴴ *
            (I.asInstrument (reset b)).kraus x k) * S b := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by
        have complete (b : Fin sectors) : (∑ x : X, ∑ k : Fin (I.size * m),
            ((I.asInstrument (reset b)).kraus x k)ᴴ * (I.asInstrument (reset b)).kraus x k) = 1 :=
          (I.asInstrument (reset b)).complete
        simp_rw [complete, Matrix.mul_one, sectorProjector, labelProjector_adj, labelProjector_sq]
        exact sum_labelProjector sector

private theorem indexed_kraus (x : X) (b : Fin sectors) (j : Fin (I.size * m)) :
    (padded I sector reset).kraus x (pathIndex I b j) = (I.asInstrument (reset b)).kraus x j * S b := by
  change sectorKraus I sector reset x (finProdFinEquiv.symm (finProdFinEquiv (b,j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- No Kraus operator in the actual direct sum changes the sector of a basis vector. -/
theorem padded_kraus_local (reset_mem : ∀ b, sector (reset b) = b)
    (x : X) (j : Fin ((padded I sector reset).rank x)) (a i : Fin d) (different : sector a ≠ sector i) :
    (padded I sector reset).kraus x j a i = 0 := by
  let p := (finProdFinEquiv : Fin sectors × Fin (I.size * m) ≃ _).symm j
  change ((I.asInstrument (reset p.1)).kraus x p.2 * S p.1) a i = 0
  rw [sectorProjector, labelProjector, EdgeDephasing.selectionProjector, Matrix.mul_diagonal]
  by_cases hi : sector i = p.1
  · have ha : a ≠ reset p.1 := fun eq => different (eq ▸ (reset_mem p.1).trans hi.symm)
    simp only [hi, decide_true, ite_true, mul_one]
    rcases (finProdFinEquiv : Fin I.size × Fin m ≃ _).surjective p.2 with ⟨⟨k,z⟩, hk⟩
    rw [← hk]
    have entry := I.coherent_entry (reset p.1) a i x k z
    simp only [InstrumentDilation.embed_coordinate] at entry
    simpa only [ha, and_false, ite_false] using entry
  · simp [hi]

/-- The new effect is the direct sum of the original effect's sector compressions. -/
theorem padded_effect (x : X) :
    V19TrialDilation.effect (padded I sector reset) x =
      ∑ b, (S b)ᴴ * I.effect x * S b := by
  change (∑ j : Fin (sectors * (I.size * m)),
    (sectorKraus I sector reset x (finProdFinEquiv.symm j))ᴴ *
      sectorKraus I sector reset x (finProdFinEquiv.symm j)) = _
  rw [← (finProdFinEquiv : Fin sectors × Fin (I.size * m) ≃ _).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp only [sectorKraus, Matrix.conjTranspose_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [← I.asInstrument_effect (reset b) x]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rfl

/-- Every coarse effect commutes with every enclosed input sector. -/
theorem padded_effect_commutes (x : X) (b : Fin sectors) :
    S b * V19TrialDilation.effect (padded I sector reset) x =
      V19TrialDilation.effect (padded I sector reset) x * S b := by
  rw [padded_effect, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  have adj : (S a)ᴴ = S a := labelProjector_adj sector a
  rw [adj]
  have left : S b * (S a * I.effect x * S a) = S b * S a * I.effect x * S a := by
    simp only [Matrix.mul_assoc]
  rw [left, Matrix.mul_assoc (S a * I.effect x) (S a) (S b)]
  by_cases h : a = b
  · subst a
    have idem : S b * S b = S b := labelProjector_sq sector b
    simp only [idem]
  · simp only [sector_orthogonal sector (Ne.symm h), sector_orthogonal sector h, Matrix.zero_mul, Matrix.mul_zero]

/-- A sector-supported input has exactly the original Born weight in each bin. -/
theorem padded_effect_trace (x : X) (b : Fin sectors) (ρ : Operator d)
    (supported : S b * ρ * (S b)ᴴ = ρ) :
    (V19TrialDilation.effect (padded I sector reset) x * ρ).trace = (I.effect x * ρ).trace := by
  rw [padded_effect, Matrix.sum_mul, Matrix.trace_sum]
  have term (a : Fin sectors) : ((S a)ᴴ * I.effect x * S a * ρ).trace =
      if a = b then (I.effect x * ρ).trace else 0 := by
    have cycle : ((S a)ᴴ * I.effect x * S a * ρ).trace =
        (I.effect x * (S a * ρ * (S a)ᴴ)).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm ((S a)ᴴ) (I.effect x * S a * ρ)
    rw [cycle]
    by_cases h : a = b
    · subst a
      simp only [supported, ite_true]
    · have zero : S a * ρ * (S a)ᴴ = 0 := by
        calc
          _ = S a * (S b * ρ * (S b)ᴴ) * (S a)ᴴ := by rw [supported]
          _ = (S a * S b) * ρ * (S b)ᴴ * (S a)ᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by simp [sector_orthogonal sector h]
      simp [zero,h]
  simp only [Matrix.mul_assoc] at term ⊢
  simp_rw [term]
  simp

/-- Recovery keeps the genuine physical output coordinate and all off-diagonal
entries on it and on the reference. There is no normalization of a branch. -/
theorem padded_recover (x : X) (b : Fin sectors) {r : ℕ} (ρ : JointOperator d r)
    (supported : (S b ⊗ₖ (1 : Operator r)) * ρ * (S b ⊗ₖ (1 : Operator r))ᴴ = ρ) :
    V19TerminalWorkspace.recover I (reset b) (padded I sector reset) x (pathIndex I b)
      (V19TerminalWorkspace.selected (padded I sector reset) x ρ) =
      ∑ j, if I.report j = x then
        let K := I.kraus j ⊗ₖ (1 : Operator r)
        K * ρ * Kᴴ
      else 0 := by
  rw [V19TerminalWorkspace.recover_selected I (reset b) (padded I sector reset) x (pathIndex I b)
    (S b) (indexed_kraus I sector reset x b)]
  apply Finset.sum_congr rfl
  intro j _
  split
  · dsimp only
    have product : (I.kraus j * S b) ⊗ₖ (1 : Operator r) =
        (I.kraus j ⊗ₖ (1 : Operator r)) * (S b ⊗ₖ (1 : Operator r)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [product, Matrix.conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using
      congrArg (fun M => (I.kraus j ⊗ₖ (1 : Operator r)) * M * (I.kraus j ⊗ₖ (1 : Operator r))ᴴ) supported
  · rfl

end Sector

section Lookahead

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
  (J : Instrument Y d) (decoder : Fin (d * InstrumentDilation.workspace J) → X)

/-- Use the original compiled lookahead isometry and the actual basis decoder.
The rectangular output is the original lookahead's whole forward workspace. -/
def coarseRead : V19ReadInstrument.Read X d (d * InstrumentDilation.workspace J) where
  size := Fintype.card X
  kraus j := labelProjector decoder ((Fintype.equivFin X).symm j) * InstrumentDilation.embed J
  report := (Fintype.equivFin X).symm
  complete := by
    rw [← (Fintype.equivFin X).sum_comp]
    simp only [Equiv.symm_apply_apply]
    change ∑ x, (labelProjector decoder x * InstrumentDilation.embed J)ᴴ *
      (labelProjector decoder x * InstrumentDilation.embed J) = 1
    simp only [Matrix.conjTranspose_mul, labelProjector_adj, Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc (labelProjector decoder _) (labelProjector decoder _), labelProjector_sq]
    calc
      _ = (InstrumentDilation.embed J)ᴴ * ((∑ x, labelProjector decoder x) * InstrumentDilation.embed J) := by
        simp only [Matrix.sum_mul, Matrix.mul_sum]
      _ = 1 := by rw [sum_labelProjector, Matrix.one_mul, InstrumentDilation.embed_isometry]

/-- The new sector read decodes back to the actual forward/coarse branch, on
every sector-supported input and every retained reference. -/
theorem coarse_recover {sectors r : ℕ} (sector : Fin d → Fin sectors) (reset : Fin sectors → Fin d)
    (b : Fin sectors) (x : X) (ρ : JointOperator d r)
    (supported : (sectorProjector sector b ⊗ₖ (1 : Operator r)) * ρ *
      (sectorProjector sector b ⊗ₖ (1 : Operator r))ᴴ = ρ) :
    let I := coarseRead J decoder
    let N := padded I sector reset
    V19TerminalWorkspace.recover I (reset b) N x (pathIndex I b) (V19TerminalWorkspace.selected N x ρ) =
      let K := (labelProjector decoder x * ((V19TrialDilation.forward J :
        Operator (d * InstrumentDilation.workspace J)) *
        V19TrialDilation.init J)) ⊗ₖ (1 : Operator r)
      K * ρ * Kᴴ := by
  dsimp only
  rw [V19TrialDilation.forward_initialized, padded_recover (coarseRead J decoder) sector reset x b ρ supported]
  change (∑ j : Fin (Fintype.card X), if (Fintype.equivFin X).symm j = x then
      let K := (labelProjector decoder ((Fintype.equivFin X).symm j) * InstrumentDilation.embed J) ⊗ₖ
        (1 : Operator r)
      K * ρ * Kᴴ else 0) = _
  rw [← (Fintype.equivFin X).sum_comp]
  simp only [Equiv.symm_apply_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Lookahead

section Completion

private theorem inner_columns {a c : Type} [Fintype a]
    (M : Matrix a c ℂ) (i j : c) :
    ⟪WithLp.toLp 2 (fun k => M k i), WithLp.toLp 2 (fun k => M k j)⟫_ℂ = (Mᴴ * M) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm (M k j) (star (M k i))

/-- Complete the initialized columns independently inside each sector. -/
private theorem complete_in_sectors {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq c]
    (tag : a → b) (init : c ↪ a) (E : Matrix a c ℂ) (isometry : Eᴴ * E = 1)
    (locality : ∀ i j, tag i ≠ tag (init j) → E i j = 0) :
    ∃ U : Matrix.unitaryGroup a ℂ,
      (∀ i j, tag i ≠ tag j → (U : Matrix a a ℂ) i j = 0) ∧
      ∀ i j, (U : Matrix a a ℂ) i (init j) = E i j := by
  let Fiber (v : b) := {i : a // tag i = v}
  let initialized (v : b) : Set (Fiber v) := {i | i.val ∈ Set.range init}
  let col (v : b) (i : Fiber v) : EuclideanSpace ℂ (Fiber v) :=
    if h : i ∈ initialized v then WithLp.toLp 2 (fun j => E j.val (Classical.choose h)) else 0
  have colOrth (v : b) : Orthonormal ℂ ((initialized v).domRestrict (col v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    let p := Classical.choose i.property
    let q := Classical.choose j.property
    have hp : init p = i.val.val := Classical.choose_spec i.property
    have hq : init q = j.val.val := Classical.choose_spec j.property
    have pTag : tag (init p) = v := (congrArg tag hp).trans i.val.property
    have same : p = q ↔ i = j := by
      constructor
      · intro equal
        apply Subtype.ext
        apply Subtype.ext
        exact hp.symm.trans (equal ▸ hq)
      · intro equal
        exact init.injective (hp.trans ((congrArg (fun i => i.val.val) equal).trans hq.symm))
    change ⟪col v i.val, col v j.val⟫_ℂ = _
    simp only [col, dite_eq_left i.property, dite_eq_left j.property]
    let M : Matrix (Fiber v) c ℂ := E.submatrix Subtype.val id
    change ⟪WithLp.toLp 2 (fun k => M k p), WithLp.toLp 2 (fun k => M k q)⟫_ℂ = _
    rw [inner_columns]
    have gram : (Mᴴ * M) p q = (Eᴴ * E) p q := by
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subtype (Finset.univ.filter fun k => tag k = v) (by simp) (fun k => star (E k p) * E k q),
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : tag k = v
      · simp [h]
      · have zero := locality k p (fun eq => h (eq.trans pTag))
        simp [h, zero]
    rw [gram, isometry, Matrix.one_apply]
    simp only [same]
  have extension (v : b) : ∃ B : OrthonormalBasis (Fiber v) ℂ (EuclideanSpace ℂ (Fiber v)),
      ∀ i ∈ initialized v, B i = col v i :=
    (colOrth v).exists_orthonormalBasis_extension_of_card_eq (by simp)
  let basis (v : b) := Classical.choose (extension v)
  let block (v : b) : Matrix (Fiber v) (Fiber v) ℂ := fun i j => WithLp.ofLp (basis v j) i
  have blockUnitary (v : b) : (block v)ᴴ * block v = 1 := by
    ext i j : 1
    rw [Matrix.one_apply]
    calc
      _ = ⟪basis v i, basis v j⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = _ := (orthonormal_iff_ite.mp (basis v).orthonormal) i j
  let coordinates : a ≃ (v : b) × Fiber v := (Equiv.sigmaFiberEquiv tag).symm
  let U := (Matrix.blockDiagonal' block).submatrix coordinates coordinates
  have unitary : Uᴴ * U = 1 := by
    rw [show U = (Matrix.blockDiagonal' block).submatrix coordinates coordinates from rfl,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ coordinates coordinates coordinates,
      Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have blocks : (fun v => (block v)ᴴ * block v) = (1 : ∀ v, Matrix (Fiber v) (Fiber v) ℂ) :=
      funext blockUnitary
    rw [blocks, Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]
  refine ⟨⟨U, Matrix.mem_unitaryGroup_iff'.mpr unitary⟩, ?_, ?_⟩
  · intro i j different
    exact Matrix.blockDiagonal'_apply_ne block ⟨i,rfl⟩ ⟨j,rfl⟩ different
  · intro i j
    by_cases equal : tag i = tag (init j)
    · let v := tag (init j)
      let k : Fiber v := ⟨init j,rfl⟩
      have ready : k ∈ initialized v := ⟨j,rfl⟩
      have original : Classical.choose ready = j := init.injective (Classical.choose_spec ready)
      have entry : U i (init j) = (block v) ⟨i,equal⟩ k := by
        change Matrix.blockDiagonal' block ⟨tag i,⟨i,rfl⟩⟩ ⟨v,k⟩ = _
        have same : (⟨tag i,⟨i,rfl⟩⟩ : Sigma Fiber) = ⟨v,⟨i,equal⟩⟩ :=
          (Equiv.sigmaFiberEquiv tag).injective rfl
        rw [same]
        exact Matrix.blockDiagonal'_apply_eq block v ⟨i,equal⟩ k
      change U i (init j) = _
      rw [entry]
      change WithLp.ofLp (basis v k) ⟨i,equal⟩ = _
      rw [Classical.choose_spec (extension v) k ready]
      simp only [col, dite_eq_left ready, WithLp.ofLp_toLp, original]
    · exact (Matrix.blockDiagonal'_apply_ne block ⟨i,rfl⟩ ⟨init j,rfl⟩ equal).trans (locality i j equal).symm

variable {X : Type} [Fintype X] {d m sectors : ℕ}
  (I : V19ReadInstrument.Read X d m) (sector : Fin d → Fin sectors) (reset : Fin sectors → Fin d)

/-- The root sector persists on the enlarged data/workspace register. -/
def workspaceSector (N : Instrument X d) (sector : Fin d → Fin sectors)
    (i : Fin (d * InstrumentDilation.workspace N)) : Fin sectors :=
  sector (finProdFinEquiv.symm i).1

/-- A reversible implementation of the padded instrument can preserve every
sector on the entire workspace, including its noninitialized columns. -/
theorem padded_forward_exists (reset_mem : ∀ b, sector (reset b) = b) :
    let N := padded I sector reset
    ∃ U : Matrix.unitaryGroup (Fin (d * InstrumentDilation.workspace N)) ℂ,
      (U : Operator (d * InstrumentDilation.workspace N)) * V19TrialDilation.init N = InstrumentDilation.embed N ∧
      ∀ i j, workspaceSector N sector i ≠ workspaceSector N sector j →
        (U : Operator (d * InstrumentDilation.workspace N)) i j = 0 := by
  dsimp only
  let N := padded I sector reset
  let init : Fin d ↪ Fin (d * InstrumentDilation.workspace N) :=
    ⟨fun a => finProdFinEquiv (a, InstrumentDilation.blank N),
      fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).1⟩
  have locality (i : Fin (d * InstrumentDilation.workspace N)) (j : Fin d)
      (different : workspaceSector N sector i ≠ workspaceSector N sector (init j)) :
      InstrumentDilation.embed N i j = 0 := by
    obtain ⟨⟨a, record⟩, rfl⟩ := (InstrumentDilation.coordinate N).surjective i
    have neq : sector a ≠ sector j := by
      change sector (finProdFinEquiv.symm (finProdFinEquiv (a, InstrumentDilation.index N record))).1 ≠
        sector (finProdFinEquiv.symm (finProdFinEquiv (j, InstrumentDilation.blank N))).1 at different
      simpa only [Equiv.symm_apply_apply] using different
    rw [InstrumentDilation.embed_coordinate]
    rcases record with _ | ⟨x,k⟩
    · rfl
    exact padded_kraus_local I sector reset reset_mem x k a j neq
  obtain ⟨U, block, columns⟩ := complete_in_sectors (workspaceSector N sector) init (InstrumentDilation.embed N)
    (InstrumentDilation.embed_isometry N) locality
  refine ⟨U, ?_, block⟩
  ext i j : 1
  calc
    _ = (U : Operator (d * InstrumentDilation.workspace N)) i (init j) := by
      change ((U : Operator (d * InstrumentDilation.workspace N)) *
        InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank N)) i j =
        (U : Operator (d * InstrumentDilation.workspace N)) i (finProdFinEquiv (j, InstrumentDilation.blank N))
      simp [Matrix.mul_apply, InstrumentDilation.zeroEmbedding, mul_ite]
    _ = _ := columns i j

/-- The substituted forward, coarse read, and reverse has zero cross-sector
entries for every coarse predicate, on the full extended register. -/
theorem padded_pullback_exists (reset_mem : ∀ b, sector (reset b) = b) :
    let N := padded I sector reset
    ∃ U : Matrix.unitaryGroup (Fin (d * InstrumentDilation.workspace N)) ℂ,
      (U : Operator (d * InstrumentDilation.workspace N)) * V19TrialDilation.init N = InstrumentDilation.embed N ∧
      ∀ (pick : X → Bool) i j, workspaceSector N sector i ≠ workspaceSector N sector j →
        (((U : Operator (d * InstrumentDilation.workspace N))ᴴ * V19TrialDilation.projector N pick) *
          (U : Operator (d * InstrumentDilation.workspace N))) i j = 0 := by
  dsimp only
  let N := padded I sector reset
  obtain ⟨U, implements, block⟩ := padded_forward_exists I sector reset reset_mem
  refine ⟨U, implements, ?_⟩
  intro pick i j different
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : workspaceSector N sector i = workspaceSector N sector k
  · have ne : workspaceSector N sector k ≠ workspaceSector N sector j := fun eq => different (h.trans eq)
    rw [block k j ne, mul_zero]
  · rw [V19TrialDilation.projector, EdgeDephasing.selectionProjector, Matrix.mul_diagonal,
      Matrix.conjTranspose_apply, block k i (Ne.symm h), star_zero, zero_mul, zero_mul]

/-- The decoded branch can use any initialized completion, in particular
the sector-preserving unitary chosen above. -/
theorem selected_forward_eq (N : Instrument X d)
    (U : Matrix.unitaryGroup (Fin (d * InstrumentDilation.workspace N)) ℂ)
    (implements : (U : Operator (d * InstrumentDilation.workspace N)) * V19TrialDilation.init N =
      InstrumentDilation.embed N) (x : X) {r : ℕ} (ρ : JointOperator d r) :
    V19TerminalWorkspace.selected N x ρ =
      let K := (V19TrialDilation.projector N (fun y => decide (y = x)) *
        ((U : Operator (d * InstrumentDilation.workspace N)) * V19TrialDilation.init N)) ⊗ₖ
        (1 : Operator r)
      K * ρ * Kᴴ := by
  unfold V19TerminalWorkspace.selected
  rw [V19TrialDilation.forward_initialized, implements]

end Completion

section RootSlot

open V19RetainedWorkspace

variable {Y : Type} [Fintype Y] {d : ℕ} (root : Instrument Y d) (slots ref : ℕ) (j : Fin slots)

/-- Read one inner root slot in its existing packed memory coordinates. -/
def rootSlot : Fin (dim root slots ref) → Work root :=
  fun a => ((Fintype.equivFin (Register root slots ref)).symm a).2.1 j

/-- A representative for each value of the slot. Untested slot values in the
original quantum output are still available in the coherent read record. -/
def rootReset (base : Fin d) (reference : Fin ref) (w : Work root) : Fin (dim root slots ref) :=
  Fintype.equivFin (Register root slots ref)
    (base, Function.update (fun _ => InstrumentDilation.blank root) j w, reference)

@[simp] theorem rootSlot_reset (base : Fin d) (reference : Fin ref) (w : Work root) :
    rootSlot root slots ref j (rootReset root slots ref j base reference w) = w := by
  simp [rootSlot, rootReset]

end RootSlot

section Native

open NativeSenderOpening V19PublicKey SourceStopExecution.Recorder

open private OwfCommit.SourceStopExecution.Quantum.projector from SourceStopExecution

variable {len : ℕ → ℕ} {F : NativeTargetHash.Family} (K : Index F) (f : FunctionFamily len)
  (C : Circuit) (n b : ℕ) {paddedCount estimates sectors r : ℕ}
  (J : Instrument (V19HeavyFreshTrial.Opened K f n) C.memory)
  (repair : V19HeavyCyclicOperations.Repair (d := len) n b (padded := paddedCount) (estimates := estimates)
    (C.memory * InstrumentDilation.workspace J))
  (slot : Fin paddedCount) (seed : Fin (2 ^ V19SourceExtraction.fingerprintBits (len n) b))
  (sector : Fin C.memory → Fin sectors) (reset : Fin sectors → Fin C.memory)

local notation "ops" => (V19HeavyCyclicOperations.single K f C n b J repair)
local notation "read" => (SourceStopExecution.Recorder.Operations.read ops slot seed)

private theorem labelProjector_eq_measure {X : Type} {a : ℕ} [DecidableEq X]
    (decode : Fin a → X) (x : X) :
    labelProjector decode x = OwfCommit.SourceStopExecution.Quantum.projector decode x := by
  unfold labelProjector EdgeDephasing.selectionProjector OwfCommit.SourceStopExecution.Quantum.projector
  congr 1
  funext j
  by_cases h : decode j = x <;> simp [h]

/-- The direct-sum output for the actual source coarse record, including the
ordinary `none` bin, decodes to the old forward/postmeasurement workspace. -/
theorem native_recover (w : Fin sectors) (z : Record (V19ProtectedMiss.indicesAt n) (2^b))
    (ρ : JointOperator C.memory r)
    (supported : (sectorProjector sector w ⊗ₖ (1 : Operator r)) * ρ *
      (sectorProjector sector w ⊗ₖ (1 : Operator r))ᴴ = ρ) :
    let I := coarseRead J read
    let N := padded I sector reset
    V19TerminalWorkspace.recover I (reset w) N z (pathIndex I w) (V19TerminalWorkspace.selected N z ρ) =
      let A := (OwfCommit.SourceStopExecution.Quantum.projector read z *
        ((V19TrialDilation.forward J : Operator
          (C.memory * InstrumentDilation.workspace J)) * V19TrialDilation.init J)) ⊗ₖ (1 : Operator r)
      A * ρ * Aᴴ := by
  rw [← labelProjector_eq_measure]
  exact coarse_recover J read sector reset w z ρ supported

end Native
end
end OwfCommit.V19RootLookaheadSectorDilation
