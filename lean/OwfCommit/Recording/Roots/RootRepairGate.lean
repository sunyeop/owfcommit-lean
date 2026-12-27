import OwfCommit.Recording.Estimates.UniformEstimateActive
import OwfCommit.Recording.Estimates.UniformEstimateRepair
import OwfCommit.Recording.HeavySources.PhysicalRoot

/-! Install finite CMSZ restoration on the actual root estimate and the
observed coarse projector in the active root workspace. -/
namespace OwfCommit.RootRepairGate

open ClassicalInteraction Matrix ProverInstruments RecorderInstrument SourceRootReadout
open RetainedWorkspace HeavyWorkspaceSender HeavySourceEstimate
open UniformEstimateRepair HeavySlotRotation
open TrialDilation (init forward)
open scoped Classical
noncomputable section

open private OwfCommit.RecorderInstrument.linearGate_branch from OwfCommit.Recording.RecorderInstrument
open private OwfCommit.HeavyReachableWindow.unit_injective from OwfCommit.Recording.HeavySources.ReachableWindow
open private OwfCommit.RetainedWorkspace.lift from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair
open private OwfCommit.HeavyWorkspaceContinuation.splitWork OwfCommit.HeavyWorkspaceContinuation.align
  from OwfCommit.Recording.HeavySources.WorkspaceContinuation
open private OwfCommit.UniformEstimateActive.active_extend OwfCommit.UniformEstimateActive.data_onSlot
  from OwfCommit.Recording.Estimates.UniformEstimateActive

variable {d : ℕ} {A Ω E : Type} [Fintype A] [Fintype E]
  (J : Instrument (Option A) d)

private abbrev localDim := d * InstrumentDilation.workspace J

/-- The native sender paired with the currently active trial workspace. -/
abbrev working := Layout.product d (InstrumentDilation.workspace J)

/-- The actual front slot and sender inside the complete root bank. -/
abbrev active (slots ref : ℕ) [NeZero slots] := UniformEstimateActive.activeLayout J slots ref 0

/-- All grouping is done on the physical output, including failure. -/
def localRead {Y : Type} (label : Option A → Y) : Fin (localDim J) → Y :=
  label ∘ Option.join ∘ TrialDilation.readLabel J

variable (slots ref : ℕ) [NeZero slots]

private def spectator (reference : Fin ref) : Fin (spectators J slots ref 0) :=
  Fintype.equivFin (Spectator J slots ref 0) (fun _ => InstrumentDilation.blank J, reference)

private def block (reference : Fin ref) (M : Operator (dim J slots ref)) : Operator (localDim J) :=
  M.submatrix (fun a => (active J slots ref).coordinates.symm (a,spectator J slots ref reference))
    (fun a => (active J slots ref).coordinates.symm (a,spectator J slots ref reference))

private theorem block_onSlot (reference : Fin ref) (M : Operator (localDim J)) :
    block J slots ref reference (onSlot J slots ref 0 M) = M := by
  ext a b : 1
  change (active J slots ref).extend (active J slots ref) M _ _ = _
  rw [Layout.extend_entry]
  simp

private def asProjection {m : ℕ} (M : Operator m) : Projection m :=
  if adj : Mᴴ = M then
    if idem : M*M = M then ⟨M,adj,idem⟩ else ⟨0,Matrix.conjTranspose_zero,Matrix.zero_mul _⟩
  else ⟨0,Matrix.conjTranspose_zero,Matrix.zero_mul _⟩

private theorem asProjection_op {m : ℕ} (P : Projection m) : asProjection P.op = P := by
  rcases P with ⟨M,adj,idem⟩
  simp [asProjection,adj,idem]

/-- Extract the active projector on a fixed spectator slice. The
callback is total on arbitrary operators; all measured projectors
fall in the projection case. -/
def observedLocal (reference : Fin ref) (M : Operator (dim J slots ref)) : Projection (localDim J) :=
  asProjection (block J slots ref reference M)

private theorem localRead_projector {Y : Type} [Fintype Y] [DecidableEq Y]
    (label : Option A → Y) (y : Y) :
    (damage (forward J) (localRead J label) y).op =
      GroupedRepair.projector (forward J) (localRead J label) y := by
  have decider : (fun a b : Y => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Y) :=
    Subsingleton.elim _ _
  let U : Operator (localDim J) := forward J
  change Uᴴ * @OwfCommit.GroupedRepair.select (localDim J) Y (fun a b => Classical.propDecidable (a = b))
    (localRead J label) y * U = Uᴴ * OwfCommit.GroupedRepair.select (localRead J label) y * U
  rw [decider]

/-- The active projection is the measured one on every grouped outcome,
including the outside bin and the exact word/failure partition. -/
theorem observed_grouped {Y : Type} [Fintype Y] [DecidableEq Y] (reference : Fin ref)
    (label : Option A → Y) (y : Y) :
    observedLocal J slots ref reference
      (GroupedRepair.projector (fixedForward J slots ref) (label ∘ HeavyPhysicalRoot.read J slots ref) y) =
    damage (forward J) (localRead J label) y := by
  rw [HeavyPhysicalRoot.projector_onSlot]
  change asProjection (block J slots ref reference (onSlot J slots ref 0
    (GroupedRepair.projector (forward J) (localRead J label) y))) = _
  rw [block_onSlot,← localRead_projector J label y,asProjection_op]

section Repair

variable (estimate : Ω → Instrument E d) (value : E → ℝ) (tolerance : ℝ) (fuel : ℕ)

/-- The actual root estimator lifted over only its current workspace. -/
def activeEstimate (ω : Ω) : Instrument E (localDim J) := instrument (working J) (estimate ω)

/-- The physical estimate uses the same estimator, with identity on
the active workspace and all remaining slots. -/
theorem estimate_grouped_eq (ω : Ω) :
    HeavyHistoryWorkspace.liftEstimate J slots ref (estimate ω) =
      instrument (active J slots ref) (activeEstimate J estimate ω) := by
  unfold HeavyHistoryWorkspace.liftEstimate activeEstimate instrument
  congr 1
  funext e k
  rw [OwfCommit.UniformEstimateActive.active_extend,OwfCommit.UniformEstimateActive.data_onSlot]

/-- The same finite CMSZ sequence as `repair`, with its deterministic
live marker represented by the unique `Unit` outcome. -/
def workingRepair (ω : Ω) (e : E) (P : Projection (localDim J)) : Instrument Unit (localDim J) :=
  let I := activeEstimate J estimate ω
  let accept := fun next => decide (|value next - value e| ≤ tolerance)
  surround (OutputChannel.discard _ (InstrumentDilation.workspace I)) (init I) (init_iso I)
    (InstrumentComposition.thenBranch (restoreWork (good I accept) (observed I P) fuel)
      (fun _ => applyGate (forward I)))

set_option maxHeartbeats 500000 in
/-- The sole physical repair branch is the actual live branch, including
when the bounded alternating measurements reach their cutoff. -/
theorem workingRepair_live (ω : Ω) (e : E) (P : Projection (localDim J)) (ρ : Operator (localDim J)) :
    branchOperator (workingRepair J estimate value tolerance fuel ω e P) () ρ =
      branchOperator (repair (activeEstimate J estimate ω) P
        (fun next => decide (|value next - value e| ≤ tolerance)) fuel) true ρ := rfl

/-- Install this callback in the physical `Plan.repair` at any padded
root context. It reads the actual projector supplied by the cycle. -/
def callback (reference : Fin ref) (ω : Ω) (e : E) (M : Operator (dim J slots ref)) :
    Instrument Unit (localDim J) :=
  workingRepair J estimate value tolerance fuel ω e (observedLocal J slots ref reference M)

variable (reference : Fin ref)

/-- A true grouped experiment is the local repair and the physical slot
advance, on the whole bank with any external reference. -/
theorem grouped_branch {Y : Type} [Fintype Y] [DecidableEq Y] (label : Option A → Y) (y : Y)
    (ω : Ω) (e : E) {r : ℕ} (ρ : JointOperator (dim J slots ref) r) :
    GroupedRepair.repaired (fixedForward J slots ref) (label ∘ HeavyPhysicalRoot.read J slots ref)
        (HeavyPhysicalRoot.fix J slots ref (callback J slots ref estimate value tolerance fuel reference) ω e) y ρ =
      (applyGate (advanceGate J slots ref)).branch ()
        ((OwfCommit.RetainedWorkspace.lift J slots ref 0
          (workingRepair J estimate value tolerance fuel ω e (damage (forward J) (localRead J label) y))).branch ()
        ((GroupedRepair.measure (fixedForward J slots ref) (label ∘ HeavyPhysicalRoot.read J slots ref)).branch y ρ)) := by
  unfold GroupedRepair.repaired HeavyPhysicalRoot.fix
  rw [preparedRead_branch]
  unfold callback
  rw [observed_grouped J slots ref reference label y]

private theorem lift_eq {Y : Type} [Fintype Y] (K : Instrument Y (localDim J)) :
    OwfCommit.RetainedWorkspace.lift J slots ref 0 K = instrument (active J slots ref) K := rfl

theorem measure_grouped_eq {Y : Type} [Fintype Y] [DecidableEq Y] (label : Option A → Y) :
    GroupedRepair.measure (fixedForward J slots ref) (label ∘ HeavyPhysicalRoot.read J slots ref) =
      instrument (active J slots ref) (GroupedRepair.measure (forward J) (localRead J label)) := by
  unfold GroupedRepair.measure instrument
  congr 1
  funext y k
  exact HeavyPhysicalRoot.projector_onSlot J slots ref label y

/-- The unnormalized joint branch before the bank advances. Its input
is the retained state after the observed estimate, before the trial. -/
def beforeAdvance {Y : Type} [Fintype Y] [DecidableEq Y] (label : Option A → Y) (y : Y)
    (ω : Ω) (e : E) (ρ : Operator (dim J slots ref)) : Operator (dim J slots ref) :=
  branchOperator (OwfCommit.RetainedWorkspace.lift J slots ref 0
    (workingRepair J estimate value tolerance fuel ω e (damage (forward J) (localRead J label) y))) ()
    (branchOperator
      (GroupedRepair.measure (fixedForward J slots ref) (label ∘ HeavyPhysicalRoot.read J slots ref)) y ρ)

/-- The actual grouped read and finite repair on just the active register,
using the full unnormalized post-estimate input. -/
def localBranch {Y : Type} [Fintype Y] [DecidableEq Y] (label : Option A → Y) (y : Y)
    (ω : Ω) (e : E) (ρ : Operator (localDim J)) : Operator (localDim J) :=
  branchOperator (workingRepair J estimate value tolerance fuel ω e (damage (forward J) (localRead J label) y)) ()
    (branchOperator (GroupedRepair.measure (forward J) (localRead J label)) y ρ)

/-- Reducing the retained state after the real read and repair keeps the
precise weight and posterior on the active register. -/
theorem grouped_reduced_before_advance {Y : Type} [Fintype Y] [DecidableEq Y] (label : Option A → Y) (y : Y)
    (ω : Ω) (e : E) (ρ : Operator (dim J slots ref)) :
    (active J slots ref).reduce (beforeAdvance J slots ref estimate value tolerance fuel label y ω e ρ) =
      localBranch J estimate value tolerance fuel label y ω e ((active J slots ref).reduce ρ) := by
  unfold beforeAdvance localBranch
  rw [lift_eq,measure_grouped_eq]
  let H := active J slots ref
  let K := workingRepair J estimate value tolerance fuel ω e (damage (forward J) (localRead J label) y)
  let M := GroupedRepair.measure (forward J) (localRead J label)
  change H.reduce (branchOperator (instrument H K) () (branchOperator (instrument H M) y ρ)) = _
  exact (reduce_branch H K () (branchOperator (instrument H M) y ρ)).trans
    (congrArg (branchOperator K ()) (reduce_branch H M y ρ))

/-- The unnormalized state of the real grouped experiment, including its
physical advance. -/
def groupedDensity {Y : Type} [Fintype Y] [DecidableEq Y] (label : Option A → Y) (y : Y)
    (ω : Ω) (e : E) (ρ : Operator (dim J slots ref)) : Operator (dim J slots ref) :=
  (GroupedRepair.repaired (fixedForward J slots ref) (label ∘ HeavyPhysicalRoot.read J slots ref)
    (HeavyPhysicalRoot.fix J slots ref (callback J slots ref estimate value tolerance fuel reference) ω e)
    y (unitReference ρ)).submatrix (fun a => (a,0)) (fun a => (a,0))

theorem grouped_density {Y : Type} [Fintype Y] [DecidableEq Y] (label : Option A → Y) (y : Y)
    (ω : Ω) (e : E) (ρ : Operator (dim J slots ref)) :
    groupedDensity J slots ref estimate value tolerance fuel reference label y ω e ρ =
      rearrange J slots ref (finRotate slots) (beforeAdvance J slots ref estimate value tolerance fuel label y ω e ρ) := by
  unfold groupedDensity
  rw [grouped_branch,unitReference_branch,unitReference_branch,unitReference_branch]
  let σ := beforeAdvance J slots ref estimate value tolerance fuel label y ω e ρ
  change branchOperator (applyGate (advanceGate J slots ref)) () σ = _
  let U : Operator (dim J slots ref) := advanceGate J slots ref
  change (∑ _ : Fin 1, U * σ * Uᴴ) = _
  rw [Fintype.sum_unique]
  exact rearrangeGate_conj J slots ref (finRotate slots) σ

end Repair

/-- Successive partial traces over the current slot and its spectators
agree with the complete partial trace of the bank. -/
theorem sender_reduce (ρ : Operator (dim J slots ref)) :
    (retainedLayout J slots ref).reduce ρ = (working J).reduce ((active J slots ref).reduce ρ) := by
  ext a b : 1
  let μ := (active J slots ref).coordinates.symm
  let L := (retainedLayout J slots ref).coordinates.symm
  let term (u : Work J) (v : Fin (spectators J slots ref 0)) := ρ
    (μ (finProdFinEquiv (a,u),v)) (μ (finProdFinEquiv (b,u),v))
  change (∑ s : Fin (retainedCount J slots ref), ρ (L (a,s)) (L (b,s))) = ∑ u, ∑ v, term u v
  rw [← (Fintype.equivFin ((Fin slots → Work J) × Fin ref)).sum_comp]
  change (∑ s : (Fin slots → Work J) × Fin ref, ρ (L (a,Fintype.equivFin _ s))
    (L (b,Fintype.equivFin _ s))) = _
  simp_rw [show ∀ (x : Fin d) s, L (x,Fintype.equivFin _ s) =
    μ (finProdFinEquiv (x,(OwfCommit.HeavyWorkspaceContinuation.splitWork J slots ref 0 s).1),
      (OwfCommit.HeavyWorkspaceContinuation.splitWork J slots ref 0 s).2) from
      OwfCommit.HeavyWorkspaceContinuation.align J slots ref 0]
  change (∑ s, term (OwfCommit.HeavyWorkspaceContinuation.splitWork J slots ref 0 s).1
    (OwfCommit.HeavyWorkspaceContinuation.splitWork J slots ref 0 s).2) = _
  rw [(OwfCommit.HeavyWorkspaceContinuation.splitWork J slots ref 0).sum_comp (fun p => term p.1 p.2),
    Fintype.sum_prod_type]

variable (estimate : Ω → Instrument E d) (value : E → ℝ) (tolerance : ℝ) (fuel : ℕ) (reference : Fin ref)

/-- The sender marginal after the full physical grouped experiment is
the marginal of the active finite CMSZ kernel. The input registers may
be arbitrarily entangled. -/
theorem grouped_reduce {Y : Type} [Fintype Y] [DecidableEq Y] (label : Option A → Y) (y : Y)
    (ω : Ω) (e : E) (ρ : Operator (dim J slots ref)) :
    (retainedLayout J slots ref).reduce
      (groupedDensity J slots ref estimate value tolerance fuel reference label y ω e ρ) =
    (working J).reduce (localBranch J estimate value tolerance fuel label y ω e ((active J slots ref).reduce ρ)) := by
  rw [grouped_density,UniformEstimateSpectator.reduce_rearrange,sender_reduce,grouped_reduced_before_advance]

/-- The pre-estimate form used by the actual grouped cycle. -/
theorem cycle_grouped_reduce {Y : Type} [Fintype Y] [DecidableEq Y] (label : Option A → Y) (y : Y)
    (ω : Ω) (e : E) (ρ : Operator (dim J slots ref)) :
    (retainedLayout J slots ref).reduce
      (groupedDensity J slots ref estimate value tolerance fuel reference label y ω e
        (branchOperator (HeavyHistoryWorkspace.liftEstimate J slots ref (estimate ω)) e ρ)) =
    (working J).reduce (localBranch J estimate value tolerance fuel label y ω e
      (branchOperator (activeEstimate J estimate ω) e ((active J slots ref).reduce ρ))) := by
  rw [grouped_reduce,estimate_grouped_eq]
  exact congrArg (fun σ => (working J).reduce (localBranch J estimate value tolerance fuel label y ω e σ))
    (reduce_branch (active J slots ref) (activeEstimate J estimate ω) e ρ)

end
end OwfCommit.RootRepairGate
