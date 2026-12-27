import OwfCommit.Extraction.CHV.SourceInput

/-! Control the CHV continuation only by the reported source data. The
physical output keeps every fine-history and reference coordinate, also
on an aborted branch. -/
namespace OwfCommit.CHVSourceControl

open ClassicalInteraction TerminalWitness InstrumentDilation HeavyParentInstrument Matrix RewindCircuit
open scoped Classical Kronecker
noncomputable section

section Control
variable {Hidden A Tag : Type} [Fintype Hidden] [Fintype A]
  (tag : Hidden → Tag) {B : Tag → Type} [∀ t, Fintype (B t)]
  (localGate : ∀ t, State A →ₗᵢ[ℂ] State (B t))

/-- The input coefficients at a fixed retained record and reference.
This is a linear coordinate slice without conditioning or renormalizing. -/
def slice (ψ : State (Hidden × A)) (h : Hidden) : State A :=
  WithLp.toLp 2 fun x => ψ (h,x)

private def transform : State (Hidden × A) →ₗ[ℂ] State (Σ h : Hidden, B (tag h)) where
  toFun ψ := WithLp.toLp 2 fun q => localGate (tag q.1) (slice ψ q.1) q.2
  map_add' ψ φ := by
    ext ⟨h,b⟩
    change localGate (tag h) (slice (ψ+φ) h) b =
      localGate (tag h) (slice ψ h) b + localGate (tag h) (slice φ h) b
    have same : slice (ψ+φ) h = slice ψ h + slice φ h := rfl
    rw [same, map_add]
    rfl
  map_smul' c ψ := by
    ext ⟨h,b⟩
    change localGate (tag h) (slice (c • ψ) h) b = c * localGate (tag h) (slice ψ h) b
    have same : slice (c • ψ) h = c • slice ψ h := rfl
    rw [same, map_smul]
    rfl

private theorem norm_square (ψ : State (Hidden × A)) : ‖transform tag localGate ψ‖^2 = ‖ψ‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  change (∑ b, ‖localGate (tag h) (slice ψ h) b‖^2) = ∑ a, ‖slice ψ h a‖^2
  rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, LinearIsometry.norm_map]

/-- Apply the same local gate on all hidden records with the same accessible
tag and carry each entire hidden record and reference into the output. -/
def controlled : State (Hidden × A) →ₗᵢ[ℂ] State (Σ h : Hidden, B (tag h)) where
  toLinearMap := transform tag localGate
  norm_map' ψ := by nlinarith [norm_square tag localGate ψ, norm_nonneg (transform tag localGate ψ), norm_nonneg ψ]

theorem controlled_coordinate (ψ : State (Hidden × A)) (h : Hidden) (b : B (tag h)) :
    controlled tag localGate ψ ⟨h,b⟩ = localGate (tag h) (slice ψ h) b := rfl

end Control

section Coordinates

variable {A B : Type} [Fintype A] [Fintype B]

/-- Relabel a complete physical basis while preserving amplitudes. -/
def relabel (e : A ≃ B) : State A →ₗᵢ[ℂ] State B where
  toLinearMap :=
    { toFun := fun ψ => WithLp.toLp 2 fun b => ψ (e.symm b)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  norm_map' ψ := by
    have square : ‖(WithLp.toLp 2 fun b => ψ (e.symm b) : State B)‖^2 = ‖ψ‖^2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e.symm.sum_comp (fun a => ‖ψ a‖^2)
    change ‖(WithLp.toLp 2 fun b => ψ (e.symm b) : State B)‖ = ‖ψ‖
    nlinarith [norm_nonneg (WithLp.toLp 2 fun b => ψ (e.symm b) : State B), norm_nonneg ψ]

theorem relabel_coordinate (e : A ≃ B) (ψ : State A) (b : B) :
    relabel e ψ b = ψ (e.symm b) := rfl

end Coordinates

section Native

variable {X : Type} {m : ℕ} (P : Program X m) (r : ℕ)

abbrev Hidden := Record P.instrument × Fin r
abbrev NativeInput := Fin ((m * workspace P.instrument) * r)

/-- The selected source coordinate convention, with the original sender
coordinate inside the instrument and the inaccessible reference last. -/
def coordinates : (Hidden P r × Fin m) ≃ NativeInput P r where
  toFun q := finProdFinEquiv (coordinate P.instrument (q.2,q.1.1),q.1.2)
  invFun p :=
    let pair := finProdFinEquiv.symm p
    let source := (coordinate P.instrument).symm pair.1
    ((source.2,pair.2),source.1)
  left_inv q := by simp
  right_inv p := by
    let q := finProdFinEquiv.symm p
    change finProdFinEquiv (coordinate P.instrument ((coordinate P.instrument).symm q.1),q.2) = p
    rw [Equiv.apply_symm_apply]
    exact finProdFinEquiv.apply_symm_apply p

/-- The only visible information from the source record. The next gate
does not read the fine path, Kraus label, or purification index. -/
def report (h : Hidden P r) : Option X := h.1.map (fun label => P.report label.1)

variable {B : Option X → Type} [∀ x, Fintype (B x)]
  (localGate : ∀ x, State (Fin m) →ₗᵢ[ℂ] State (B x))

abbrev Output := Σ h : Hidden P r, B (report P r h)

/-- The source prefix acts on the actual input layout produced by
coherent dilation of a native measured program. -/
def programPrefix : State (NativeInput P r) →ₗᵢ[ℂ] State (Output (B := B) P r) :=
  (controlled (report P r) localGate).comp (relabel (coordinates P r).symm)

theorem program_coordinate (ψ : State (NativeInput P r)) (h : Hidden P r) (b : B (report P r h)) :
    programPrefix P r localGate ψ ⟨h,b⟩ =
      localGate (report P r h) (WithLp.toLp 2 fun u => ψ (coordinates P r (h,u))) b := rfl

theorem program_live_coordinate (ψ : State (NativeInput P r)) (p : P.Path)
    (k : Fin (P.instrument.rank p)) (s : Fin r) (b : B (some (P.report p))) :
    programPrefix P r localGate ψ ⟨(some ⟨p,k⟩,s),b⟩ =
      localGate (some (P.report p)) (WithLp.toLp 2 fun u =>
        ψ (finProdFinEquiv (coordinate P.instrument (u,some ⟨p,k⟩),s))) b := rfl

/-- Repack the whole output basis into the terminal reader's live-history
and abort slots. A basis equivalence forbids deleting any hidden paths. -/
def intoLayout {T : Type} [Fintype T] (layout : Output (B := B) P r ≃ T) :
    State (NativeInput P r) →ₗᵢ[ℂ] State T :=
  (relabel layout).comp (programPrefix P r localGate)

theorem intoLayout_coordinate {T : Type} [Fintype T] (layout : Output (B := B) P r ≃ T)
    (ψ : State (NativeInput P r)) (h : Hidden P r) (b : B (report P r h)) :
    intoLayout P r localGate layout ψ (layout ⟨h,b⟩) =
      localGate (report P r h) (WithLp.toLp 2 fun u => ψ (coordinates P r (h,u))) b := by
  change programPrefix P r localGate ψ (layout.symm (layout ⟨h,b⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The actual native preparation supplies this input amplitude by
applying its own Kraus operator with the reference coordinate held fixed. -/
theorem coherent_coordinate (ψ : OpeningSpace (m*r)) (p : P.Path)
    (k : Fin (P.instrument.rank p)) (s : Fin r) (u : Fin m) :
    CHVSourceInput.coherent P ψ
      (finProdFinEquiv (coordinate P.instrument (u,some ⟨p,k⟩),s)) =
      ∑ v : Fin m, P.instrument.kraus p k u v * ψ (finProdFinEquiv (v,s)) := by
  let row := coordinate P.instrument (u,some ⟨p,k⟩)
  change (∑ v : Fin (m*r), extend r (embed P.instrument) (finProdFinEquiv (row,s)) v * ψ v) = _
  rw [← (finProdFinEquiv : Fin m × Fin r ≃ Fin (m*r)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  have entry (z : Fin r) :
      extend r (embed P.instrument) (finProdFinEquiv (row,s)) (finProdFinEquiv (v,z)) =
        P.instrument.kraus p k u v * (1 : Operator r) s z := by
    rw [extend, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change embed P.instrument row v * (1 : Operator r) s z = _
    rw [show embed P.instrument row v = _ from embed_coordinate P.instrument u v (some ⟨p,k⟩)]
  simp_rw [entry]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · rw [Matrix.one_apply_eq, mul_one]
  · intro z _ different
    simp only [Matrix.one_apply, ite_eq_right (Ne.symm different), mul_zero, zero_mul]

theorem continued_coordinate (ψ : OpeningSpace (m*r)) (p : P.Path)
    (k : Fin (P.instrument.rank p)) (s : Fin r) (b : B (some (P.report p))) :
    programPrefix P r localGate (CHVSourceInput.coherent P ψ) ⟨(some ⟨p,k⟩,s),b⟩ =
      localGate (some (P.report p)) (WithLp.toLp 2 fun u =>
        ∑ v, P.instrument.kraus p k u v * ψ (finProdFinEquiv (v,s))) b := by
  rw [program_live_coordinate]
  exact congrArg (fun z : State (Fin m) => localGate (some (P.report p)) z b)
    (congrArg (WithLp.toLp 2) (funext fun u => coherent_coordinate P r ψ p k s u))

/-- The source continuation preserves the original weight of every
complete hidden record and reference slice. -/
theorem program_weight (ψ : State (NativeInput P r)) (h : Hidden P r) :
    (∑ b, ‖programPrefix P r localGate ψ ⟨h,b⟩‖^2) =
      ∑ u, ‖ψ (coordinates P r (h,u))‖^2 := by
  simp only [program_coordinate]
  let input : State (Fin m) := WithLp.toLp 2 fun u => ψ (coordinates P r (h,u))
  change (∑ b, ‖localGate (report P r h) input b‖^2) = ∑ u, ‖input u‖^2
  rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, LinearIsometry.norm_map]

end Native

end
end OwfCommit.CHVSourceControl
