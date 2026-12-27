import OwfCommit.Recording.RecorderLinearReplay

/-!
# Linear maps for individual recorder outcomes

Compose the estimate, lookahead, measurement, inverse lookahead and repair operations with
the probability of the chosen seed. Agreement of these active maps under an isometry extends
to the transitions that also track halted probability.
-/
namespace OwfCommit.RecorderBranchMaps

open ClassicalInteraction ProverInstruments SourceStopExecution SourceStopExecution.Recorder
open Matrix
open scoped Classical ENNReal
noncomputable section

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
variable (R : Operations sites padded d estimates seeds indices fingerprints Image)
variable [Nonempty (Fin seeds)]

private def branch {Y : Type} [Fintype Y] (I : Instrument Y d) (y : Y) :
    Operator d →ₗ[ℝ] Operator d where
  toFun ρ := ∑ j, I.kraus y j * ρ * (I.kraus y j)ᴴ
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

private def rotate (U : unitaryGroup (Fin d) ℂ) : Operator d →ₗ[ℝ] Operator d where
  toFun ρ := U.val * ρ * U.valᴴ
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' a x := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private theorem rotate_density (U : unitaryGroup (Fin d) ℂ) (ρ : State d) :
    rotate U ρ.density = (Quantum.rotate U ρ).density := rfl

private theorem branch_density {Y : Type} [Fintype Y] (I : Instrument Y d)
    (ρ : State d) (y : Y) :
    branch I y ρ.density = (Quantum.law I ρ y).toReal • (Quantum.posterior I ρ y).density :=
  (Quantum.posterior_weight I ρ y).symm

private theorem weighted_trace (w : ℝ) (ρ : State d) : (w • ρ.density).trace.re = w := by
  simp [Matrix.trace_smul, ρ.normalized, Complex.real_smul]

private theorem map_inj_apply {X Y : Type} (μ : PMF X) (f : X → Y)
    (inj : Function.Injective f) (x : X) : μ.map f (f x) = μ x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y h
    have ne : f x ≠ f y := fun he => h (inj he).symm
    simp [ne]

private theorem bind_single_apply {X Y : Type} (μ : PMF X) (f : X → PMF Y) (x : X) (y : Y)
    (unique : ∀ x', x' ≠ x → f x' y = 0) : μ.bind f y = μ x * f x y := by
  rw [PMF.bind_apply, tsum_eq_single x]
  intro x' hx'
  rw [unique x' hx', mul_zero]

private theorem map_zero {X Y : Type} (μ : PMF X) (f : X → Y) (y : Y)
    (none : ∀ x, y ≠ f x) : μ.map f y = 0 := by
  simp [PMF.map_apply, none]

private theorem draw_none (s : Memory d) (c : Fin padded) (h : s.alive = true) :
    R.draw s c none = Quantum.law R.estimate s.state none := by
  unfold Operations.draw
  simp only [h, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [bind_single_apply _ _ none]
  · simp [PMF.pure_apply]
  · intro x hx
    rcases x with _ | e
    · exact (hx rfl).elim
    · rw [PMF.bind_apply]
      simp only [PMF.bind_apply]
      simp

private theorem draw_some (s : Memory d) (c : Fin padded) (h : s.alive = true)
    (e : Fin estimates) (g : Fin seeds) (z : Record indices fingerprints) (ok : Bool) :
    R.draw s c (some (e,g,z,ok)) = Quantum.law R.estimate s.state (some e) *
      (PMF.uniformOfFintype (Fin seeds) g *
        (Quantum.law (Quantum.measure (R.read c g)) (R.prepared s.state e) z *
          Quantum.law (R.repair e c g z) (R.repairedInput s.state e c g z) ok)) := by
  unfold Operations.draw
  simp only [h, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [bind_single_apply _ _ (some e)]
  · dsimp only
    rw [bind_single_apply _ _ g]
    · rw [bind_single_apply _ _ z]
      · rw [map_inj_apply _ _ (fun _ _ he => by simpa using he)]
      · intro z' hz'
        apply map_zero
        intro ok' eq
        exact hz' (by simpa using (congrArg (fun x : Outcome estimates seeds indices fingerprints =>
          x.map fun p => p.2.2.1) eq).symm)
    · intro g' hg'
      rw [PMF.bind_apply]
      have each z' : (Quantum.law (R.repair e c g' z') (R.repairedInput s.state e c g' z')).map
          (fun b => some (e,g',z',b)) (some (e,g,z,ok)) = 0 := by
        apply map_zero
        intro ok' eq
        exact hg' (by simpa using (congrArg (fun x : Outcome estimates seeds indices fingerprints =>
          x.map fun p => p.2.1) eq).symm)
      simp [each]
  · intro e' he'
    rcases e' with _ | e'
    · simp [PMF.pure_apply]
    · have hne : e ≠ e' := fun h => he' (congrArg some h.symm)
      rw [PMF.bind_apply]
      simp only [PMF.bind_apply]
      have each g' z' : (Quantum.law (R.repair e' c g' z') (R.repairedInput s.state e' c g' z')).map
          (fun b => some (e',g',z',b)) (some (e,g,z,ok)) = 0 := by
        apply map_zero
        intro ok' eq
        exact hne (by simpa using (congrArg (fun x : Outcome estimates seeds indices fingerprints =>
          x.map Prod.fst) eq))
      simp [each]

/-- The local branch uses the actual estimate, fresh seed, coarse projector,
inverse trial and repair in chronological order. -/
def active (c : Fin padded) : Outcome estimates seeds indices fingerprints →
    Operator d →ₗ[ℝ] Operator d
  | none => branch R.estimate none
  | some (e,g,z,ok) => (PMF.uniformOfFintype (Fin seeds) g).toReal •
      ((branch (R.repair e c g z) ok).comp ((rotate (star R.lookahead)).comp
        ((branch (Quantum.measure (R.read c g)) z).comp
          ((rotate R.lookahead).comp (branch R.estimate (some e))))))

private theorem active_some (s : Memory d) (c : Fin padded) (h : s.alive = true)
    (e : Fin estimates) (g : Fin seeds) (z : Record indices fingerprints) (ok : Bool) :
    active R c (some (e,g,z,ok)) s.state.density =
      (R.draw s c (some (e,g,z,ok))).toReal • (R.advance s c (some (e,g,z,ok))).state.density := by
  simp only [active, LinearMap.smul_apply, LinearMap.comp_apply, draw_some R s c h,
    ENNReal.toReal_mul, branch_density, map_smul, rotate_density, Operations.prepared,
    Operations.repairedInput, Operations.advance, smul_smul]
  congr 1
  ring

/-- For the implemented recorder, normalization can be postponed for any
fixed tape. Estimate abort and failed repair retain only their trace. -/
def localActions : RecorderLinearReplay.Local R.kernel where
  failure := none
  continues := fun o => o.elim false fun p => p.2.2.2
  failure_stops := rfl
  active := active R
  alive := by rintro s c (_ | ⟨e,g,z,ok⟩) <;> rfl
  stopped := by intro s c h; simp [Operations.kernel, Operations.draw, h]
  mass := by
    rintro s c (_ | ⟨e,g,z,ok⟩) h
    · change (branch R.estimate none s.state.density).trace.re = (R.draw s c none).toReal
      rw [branch_density, draw_none R s c h, weighted_trace]
    · rw [active_some R s c h, weighted_trace]
      rfl
  next := by
    rintro s c (_ | ⟨e,g,z,ok⟩) h ha
    · cases ha
    · exact active_some R s c h e g z ok

/-- One isometric flag sector can run the original local instruments. It
suffices to verify their active branch products on that initialized sector. -/
theorem embed_transition {e : ℕ} {OtherImage : Type}
    (S : Operations sites padded e estimates seeds indices fingerprints OtherImage)
    (V : RewindCircuit.Rect d e) (isometry : Vᴴ * V = 1)
    (branchAction : ∀ c o ρ, V * active R c o ρ * Vᴴ = active S c o (V * ρ * Vᴴ))
    (c : Fin padded) (o : Outcome estimates seeds indices fingerprints)
    (b : RecorderLinearReplay.Blocks d) :
    RecorderLinearReplay.Blocks.embed V ((localActions R).transition c o b) =
      (localActions S).transition c o (RecorderLinearReplay.Blocks.embed V b) :=
  (localActions R).embed_transition (localActions S) V isometry rfl rfl branchAction c o b

end
end OwfCommit.RecorderBranchMaps
