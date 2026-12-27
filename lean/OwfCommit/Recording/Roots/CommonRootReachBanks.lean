import OwfCommit.Recording.Roots.CommonRootReachSource

/-!
# Blank root slots in a larger recording register

For a positive joint state, a blank slot in the reduced root register is equivalent to
support on the corresponding blank sector of the full register. Tracing out the source
register preserves the reported outcome of a supported stopping experiment.
-/
namespace OwfCommit.CommonRootReachBanks
open Matrix ClassicalInteraction SourceRootReadout ProverInstruments RecorderInstrument
open HeavyWorkspaceSender RetainedWorkspace
open scoped Classical ComplexOrder
noncomputable section

private theorem zero_column {n : ℕ} {M : Operator n} (hp : M.PosSemidef) {i : Fin n} (hz : M i i = 0) (j : Fin n) :
    M j i = 0 := by
  have star_single : star (Pi.single i (1 : ℂ) : Fin n → ℂ) = Pi.single i 1 := by
    funext a
    by_cases ha : a = i
    · subst a
      simp
    · simp [Pi.single_eq_of_ne ha]
  have quad : star (Pi.single i (1 : ℂ)) ⬝ᵥ M *ᵥ Pi.single i 1 = 0 := by
    rw [star_single, Matrix.mulVec_single_one, single_one_dotProduct]
    exact hz
  have col := hp.dotProduct_mulVec_zero_iff.mp quad
  rw [Matrix.mulVec_single_one] at col
  exact congrFun col j

open CommonRootReachSource

theorem supported_reduce_iff {d w : ℕ} (L : Layout d w) (good : Fin d → Prop) (M : Operator L.dim)
    (hp : M.PosSemidef) : Supported good (L.reduce M) ↔ Supported (fun a => good (L.coordinates a).1) M := by
  constructor
  · intro h a b off
    have diag (k : Fin L.dim) (bad : ¬ good (L.coordinates k).1) : M k k = 0 := by
      let u := (L.coordinates k).1
      let entry := fun s : Fin w => M (L.coordinates.symm (u,s)) (L.coordinates.symm (u,s))
      have zsum : ∑ s, entry s = 0 := h u u (Or.inl bad)
      have rs : ∑ s, (entry s).re = 0 := by
        simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re zsum
      have en (s : Fin w) : 0 ≤ entry s := hp.diag_nonneg
      have vals (s : Fin w) : entry s = 0 := by
        have rz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => (Complex.nonneg_iff.mp (en s)).1)).mp rs s (Finset.mem_univ s)
        exact Complex.ext rz (Complex.nonneg_iff.mp (en s)).2.symm
      have vk := vals (L.coordinates k).2
      simpa only [entry,u,Prod.mk.eta,Equiv.symm_apply_apply] using vk
    rcases off with ha | hb
    · have herm : star (M b a) = M a b := congrArg (fun K : Operator L.dim => K a b) hp.1.eq
      exact herm.symm.trans (by rw [zero_column hp (diag a ha) b, star_zero])
    · exact zero_column hp (diag b hb) a
  · intro h a b off
    change ∑ s, M (L.coordinates.symm (a,s)) (L.coordinates.symm (b,s)) = 0
    apply Finset.sum_eq_zero
    intro s _
    apply h
    simpa only [Equiv.apply_symm_apply] using off

section Banks

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
  (J : Instrument X d) (rootSlots rootRef : ℕ)
  (S : Instrument Y (dim J rootSlots rootRef)) (sourceSlots sourceRef : ℕ)

local notation "outer" => (retainedLayout S sourceSlots sourceRef)

private def slotBlank (j : Fin rootSlots) (a : Fin (dim J rootSlots rootRef)) : Prop :=
  ((Fintype.equivFin (Register J rootSlots rootRef)).symm a).2.1 j = InstrumentDilation.blank J

/-- A sector of the full source register defined by one inner root slot. -/
def innerSector (j : Fin rootSlots) (a : Fin (outer).dim) : Prop :=
  slotBlank J rootSlots rootRef j ((outer).coordinates a).1

private theorem inner_blank_eq (j : Fin rootSlots) (ρ : Operator (dim J rootSlots rootRef)) :
    BlankAt J rootSlots rootRef j ρ ↔ Supported (slotBlank J rootSlots rootRef j) ρ := by
  let pack := Fintype.equivFin (Register J rootSlots rootRef)
  constructor
  · intro h a b off
    have eq := h (pack.symm a) (pack.symm b) off
    simpa only [pack,Equiv.apply_symm_apply] using eq
  · intro h a b off
    apply h (pack a) (pack b)
    simpa only [slotBlank,pack,Equiv.symm_apply_apply] using off

/-- For a positive state, a blank inner marginal is equivalent to full
support on that slot's blank sector, even with an entangled outer bank. -/
theorem blank_reduce_iff (j : Fin rootSlots) (ρ : State (outer).dim) :
    BlankAt J rootSlots rootRef j ((outer).reducedState ρ).density ↔
      Supported (innerSector J rootSlots rootRef S sourceSlots sourceRef j) ρ.density :=
  (inner_blank_eq J rootSlots rootRef j _).trans
    (supported_reduce_iff (outer) (slotBlank J rootSlots rootRef j) ρ.density ρ.positive)

/-- A supported ordinary send projects to the same public report and
inner posterior. -/
theorem action_support {Control : Type} (U : Action Control (dim J rootSlots rootRef)) (ρ : State (outer).dim)
    {msg : Message} {ctrl : Control} {σ : State (outer).dim}
    (seen : some (msg,ctrl,σ) ∈ ((action (outer) U).run ρ).support) :
    some (msg,ctrl,(outer).reducedState σ) ∈ (U.run ((outer).reducedState ρ)).support := by
  rw [← action_run (outer) U ρ]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨some (msg,ctrl,σ),seen,rfl⟩

theorem action_window {Control : Type} (U : Action Control d) (used : ℕ) (ρ : State (outer).dim)
    {msg : Message} {ctrl : Control} {σ : State (outer).dim}
    (seen : some (msg,ctrl,σ) ∈ ((action (outer) (action (retainedLayout J rootSlots rootRef) U)).run ρ).support)
    (ready : HeavyPhysicalRoot.Window J rootSlots rootRef used ((outer).reducedState ρ).density) :
    HeavyPhysicalRoot.Window J rootSlots rootRef used ((outer).reducedState σ).density := by
  intro j live
  exact HeavyReachableWindow.action_blank J rootSlots rootRef U _
    (action_support J rootSlots rootRef S sourceSlots sourceRef (action (retainedLayout J rootSlots rootRef) U) ρ seen)
    j (ready j live)

end Banks

section Lift

variable {X Ω E A : Type} [Fintype X] [Fintype Ω] [Fintype E] [Fintype A] {d : ℕ}
  (S : Instrument X d) (sourceSlots sourceRef : ℕ)
local notation "outer" => (retainedLayout S sourceSlots sourceRef)

theorem retained_initial (reference : Fin sourceRef) (ρ : State d) :
    (outer).reducedState (HeavyHistoryWorkspace.initialized S sourceSlots sourceRef reference ρ).state = ρ := by
  rw [← retained_initialized,Layout.reducedState_initialized]

/-- Keep the complete actual root stop label when projecting its outer
source bank away. -/
theorem lifted_stop_support (P : Plan Ω E A d) (T : ℕ) [NeZero T] (ρ : State (outer).dim)
    {z : StoppedOutcome Ω E A T} {σ : State (outer).dim}
    (seen : (z,σ) ∈ (PreKeyInstrument.measured
      ((HeavyReachableWindow.liftPlan S sourceSlots sourceRef P).liveStopped T) ρ).support) :
    (z,(outer).reducedState σ) ∈ (PreKeyInstrument.measured (P.liveStopped T) ((outer).reducedState ρ)).support := by
  rw [← CommonPhysicalRoot.lifted_stop_map S sourceSlots sourceRef P T ρ]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(z,σ),seen,rfl⟩

end Lift

end
end OwfCommit.CommonRootReachBanks
