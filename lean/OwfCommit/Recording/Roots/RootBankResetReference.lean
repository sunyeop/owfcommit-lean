import OwfCommit.Recording.Roots.RootBankReset

/-! Clearing the root work registers preserves the joint state of the
sender and both references, including all off-diagonal entries. -/
namespace OwfCommit.RootBankResetReference

open Matrix ClassicalInteraction RecorderInstrument SourceRootReadout ProverInstruments SourceStopExecution
open RetainedWorkspace HeavyWorkspaceSender RootBankReset
open scoped Classical Kronecker ENNReal
noncomputable section

open private OwfCommit.RecorderInstrument.keepLabel_at from OwfCommit.Recording.RecorderInstrument
open private OwfCommit.HeavyWorkspaceSender.density_injective from OwfCommit.Recording.HeavySources.WorkspaceSender

section Slice

variable {m q : ℕ}

/-- Keep one pair of reference indices, which may be distinct. -/
def slice (ρ : JointOperator m q) (x y : Fin q) : Operator m := fun i j => ρ (i,x) (j,y)

private theorem slice_left (K : Operator m) (ρ : JointOperator m q) (x y : Fin q) :
    slice (extendReference m q K * ρ) x y = K * slice ρ x y := by
  ext i j : 1
  change ((K ⊗ₖ (1 : Operator q)) * ρ) (i,x) (j,y) = (K * slice ρ x y) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply, slice, mul_ite, ite_mul]

private theorem slice_right (K : Operator m) (ρ : JointOperator m q) (x y : Fin q) :
    slice (ρ * extendReference m q K) x y = slice ρ x y * K := by
  ext i j : 1
  change (ρ * (K ⊗ₖ (1 : Operator q))) (i,x) (j,y) = (slice ρ x y * K) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply, slice, mul_ite]

/-- A local Kraus instrument acts on every reference matrix slice by the
same unnormalized branch map, with no condition on positivity of a slice. -/
theorem slice_branch {Y : Type} [Fintype Y] (A : Instrument Y m) (z : Y) (ρ : JointOperator m q) (x y : Fin q) :
    slice (A.branch z ρ) x y = branchOperator A z (slice ρ x y) := by
  ext i j : 1
  unfold slice Instrument.branch branchOperator
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  let K := A.kraus z k
  have adj : (extendReference m q K)ᴴ = extendReference m q Kᴴ := by
    change (K ⊗ₖ (1 : Operator q))ᴴ = Kᴴ ⊗ₖ (1 : Operator q)
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  change slice (extendReference m q K * ρ * (extendReference m q K)ᴴ) x y i j =
    (K * slice ρ x y * Kᴴ) i j
  rw [adj, slice_right, slice_left]

end Slice

section Reset

variable {X Ω : Type} [Fintype X] [Fintype Ω] {d q : ℕ} (J : Instrument X d) (slots ref : ℕ)

private abbrev TrialSlots := Fin slots → Work J
private abbrev pack := Fintype.equivFin (Register J slots ref)

/-- The matrix on the sender, the original reference, and the additional
untouched reference after tracing out only the root trial slots. -/
def kept (ρ : JointOperator (dim J slots ref) q) :
    Matrix (Fin d × Fin ref × Fin q) (Fin d × Fin ref × Fin q) ℂ :=
  fun a b => ∑ t : TrialSlots J slots,
    ρ (pack J slots ref (a.1,t,a.2.1),a.2.2) (pack J slots ref (b.1,t,b.2.1),b.2.2)

theorem reset_entry (ρ : JointOperator (dim J slots ref) q) (a b : Register J slots ref) (x y : Fin q) :
    ((reset J slots ref).branch () ρ) (pack J slots ref a,x) (pack J slots ref b,y) =
      if a.2.1 = (fun _ => InstrumentDilation.blank J) ∧ b.2.1 = (fun _ => InstrumentDilation.blank J) then
        ∑ t : TrialSlots J slots,
          ρ (pack J slots ref (a.1,t,a.2.2),x) (pack J slots ref (b.1,t,b.2.2),y)
      else 0 := by
  change slice ((reset J slots ref).branch () ρ) x y (pack J slots ref a) (pack J slots ref b) = _
  rw [slice_branch]
  exact RootBankReset.reset_entry J slots ref a b (slice ρ x y)

/-- Preserve the joint kept state, with arbitrary correlations with the
discarded workspace and with distinct basis indices on either reference. -/
theorem reset_kept (ρ : JointOperator (dim J slots ref) q) :
    kept J slots ref ((reset J slots ref).branch () ρ) = kept J slots ref ρ := by
  ext a b : 1
  rcases a with ⟨a,u,x⟩
  rcases b with ⟨b,v,y⟩
  have same := RootBankReset.marginal J slots ref (slice ρ x y) a b u v
  simp only [← slice_branch, slice] at same
  exact same

/-- The same preservation holds separately within each original root
outcome, with all of its probability mass and correlations. -/
theorem afterRoot_kept (A : Instrument Ω (dim J slots ref)) (ω : Ω)
    (ρ : JointOperator (dim J slots ref) q) :
    kept J slots ref ((afterRoot J slots ref A).branch ω ρ) = kept J slots ref (A.branch ω ρ) := by
  have branch := OwfCommit.RecorderInstrument.keepLabel_at A (fun _ => reset J slots ref) ω ρ
  change (afterRoot J slots ref A).branch ω ρ = (reset J slots ref).branch () (A.branch ω ρ) at branch
  rw [branch]
  exact reset_kept J slots ref _

local notation "L" => retainedLayout J slots ref

private theorem packed_coordinates (a : Fin d) (t : TrialSlots J slots) (u : Fin ref) :
    (L).coordinates.symm (a,Fintype.equivFin _ (t,u)) = pack J slots ref (a,t,u) := by
  apply (L).coordinates.injective
  rw [Equiv.apply_symm_apply]
  change _ = (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (TrialSlots J slots × Fin ref)))
    ((pack J slots ref).symm (pack J slots ref (a,t,u)))
  rw [Equiv.symm_apply_apply]
  rfl

/-- The ordinary sender marginal also survives when both the old slots
and the original reference are traced out. -/
theorem reset_reduce (ρ : Operator (dim J slots ref)) :
    (L).reduce (branchOperator (reset J slots ref) () ρ) = (L).reduce ρ := by
  ext a b : 1
  have entries (U : Operator (dim J slots ref)) : (L).reduce U a b =
      ∑ u : Fin ref, ∑ t : TrialSlots J slots, U (pack J slots ref (a,t,u)) (pack J slots ref (b,t,u)) := by
    unfold Layout.reduce
    rw [← (Fintype.equivFin (TrialSlots J slots × Fin ref)).sum_comp, Fintype.sum_prod_type_right]
    simp only [packed_coordinates]
  calc
    _ = _ := entries (branchOperator (reset J slots ref) () ρ)
    _ = ∑ u : Fin ref, ∑ t : TrialSlots J slots, ρ (pack J slots ref (a,t,u)) (pack J slots ref (b,t,u)) :=
      Finset.sum_congr rfl fun u _ => RootBankReset.marginal J slots ref ρ a b u u
    _ = _ := (entries ρ).symm

theorem afterRoot_reduce (A : Instrument Ω (dim J slots ref)) (ω : Ω) (ρ : Operator (dim J slots ref)) :
    (L).reduce (branchOperator (afterRoot J slots ref A) ω ρ) = (L).reduce (branchOperator A ω ρ) :=
  (congrArg (L).reduce (afterRoot_branch J slots ref A ω ρ)).trans (reset_reduce J slots ref _)

/-- The root response law keeps the original weights, including zero-mass
labels. -/
theorem afterRoot_law (A : Instrument Ω (dim J slots ref)) (ρ : State (dim J slots ref)) :
    Quantum.law (afterRoot J slots ref A) ρ = Quantum.law A ρ := by
  ext ω
  rw [Quantum.law_apply, Quantum.law_apply]
  let T := branchOperator (afterRoot J slots ref A) ω ρ.density
  let U := branchOperator A ω ρ.density
  change ENNReal.ofReal T.trace.re = ENNReal.ofReal U.trace.re
  apply congrArg (fun z : ℂ => ENNReal.ofReal z.re)
  calc
    T.trace = ((L).reduce T).trace := ((L).reduce_trace T).symm
    _ = ((L).reduce U).trace := congrArg Matrix.trace (afterRoot_reduce J slots ref A ω ρ.density)
    _ = U.trace := (L).reduce_trace U

set_option backward.isDefEq.respectTransparency false in
/-- The sender's conditional posterior agrees at each supported root
outcome, as a consequence of the unnormalized branch identity. -/
theorem afterRoot_posterior (A : Instrument Ω (dim J slots ref)) (ρ : State (dim J slots ref)) (ω : Ω)
    (seen : ω ∈ (Quantum.law A ρ).support) :
    (L).reducedState (Quantum.posterior (afterRoot J slots ref A) ρ ω) =
      (L).reducedState (Quantum.posterior A ρ ω) := by
  let B := afterRoot J slots ref A
  let p := (Quantum.law A ρ ω).toReal
  have nz : p ≠ 0 := (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp seen) (PMF.apply_ne_top _ _)).ne'
  have first := congrArg (L).reduce (Quantum.posterior_weight B ρ ω)
  have second := congrArg (L).reduce (Quantum.posterior_weight A ρ ω)
  change (L).reduce ((Quantum.law B ρ ω).toReal • (Quantum.posterior B ρ ω).density) =
    (L).reduce (branchOperator B ω ρ.density) at first
  change (L).reduce (p • (Quantum.posterior A ρ ω).density) = (L).reduce (branchOperator A ω ρ.density) at second
  rw [Layout.reduce_smul] at first second
  have law : Quantum.law B ρ = Quantum.law A ρ := afterRoot_law J slots ref A ρ
  have reduced : (L).reduce (branchOperator B ω ρ.density) = (L).reduce (branchOperator A ω ρ.density) :=
    afterRoot_reduce J slots ref A ω ρ.density
  rw [law,reduced, ← second] at first
  change p • (L).reduce (Quantum.posterior B ρ ω).density = p • (L).reduce (Quantum.posterior A ρ ω).density at first
  apply OwfCommit.HeavyWorkspaceSender.density_injective
  change (L).reduce (Quantum.posterior B ρ ω).density = (L).reduce (Quantum.posterior A ρ ω).density
  simpa only [smul_smul, inv_mul_cancel₀ nz, one_smul] using congrArg (fun M : Operator d => p⁻¹ • M) first

end Reset
end
end OwfCommit.RootBankResetReference
