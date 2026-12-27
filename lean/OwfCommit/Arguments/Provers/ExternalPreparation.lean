import OwfCommit.Arguments.Provers.ScreenedFactors
import OwfCommit.Arguments.Provers.GraphPreparation
import OwfCommit.Arguments.Provers.ResponsePreparation
import OwfCommit.Arguments.Provers.SelectedWire

/-! Evaluate the opening state path by path, retaining the prover's
conditional quantum register and the receiver's selected transcript. -/
namespace OwfCommit.NPExternalPreparation
open ClassicalInteraction ProverInstruments ArgumentReduction ProverResponseLaw ResponseMeasurement Matrix
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.NPGraphPreparation.Choice from OwfCommit.Arguments.Provers.GraphPreparation
open private OwfCommit.ProverResponseLaw.Sectors.output_blocks OwfCommit.ProverResponseLaw.Sectors.block from OwfCommit.Arguments.Graph.ProverResponseLaw

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {P : BitProtocol} {n m : ℕ} (L : CircuitSoundness.Length P n m)
  (S : Sectors U D A P n L.round)

def pathState (c : OwfCommit.NPGraphPreparation.Choice L) (i : Fin S.size) : Operator L.test.dim :=
  let T := NPGraphPreparation.kraus L c * NPResponsePreparation.fullColumns S i
  T * (response U A P n false (S.index i).val).state.density * Tᴴ

theorem state_paths : L.test.state =
    ∑ c, ∑ i, (prefixWeight (before U D A P n) S.index i : ℂ) • pathState L S c i := by
  rw [← NPGraphPreparation.state_eq]
  apply Finset.sum_congr rfl
  intro c _
  rw [show L.round.density = L.round.outputState false from rfl,
    OwfCommit.ProverResponseLaw.Sectors.output_blocks S false]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    OwfCommit.ProverResponseLaw.Sectors.block,Response.outState,pathState,
    NPResponsePreparation.fullColumns,Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable (U D A P n) (valid : PublicStop.Rule) (slot : ℕ)
local notation "scr" => NPSelectedWire.screen U A P n valid slot

private theorem screen_cases (p : Prepared (U.machines.Memory A n) P n) :
    scr p = none ∨ scr p = some p := by
  cases p with
  | abort => exact Or.inl rfl
  | live x G j t st =>
    cases h : (HamiltonianProtocol.edgeOrder G.vertices)[slot]? <;>
      simp [NPSelectedWire.screen,Prepared.graph,h]
  | fallback G π s r =>
    cases h : (HamiltonianProtocol.edgeOrder G.vertices)[slot]? <;>
      simp [NPSelectedWire.screen,Prepared.graph,h]

/-- A surviving prepared trajectory retains exactly its original point
mass under the real selected receiver. -/
theorem selected_mass (p : Prepared (U.machines.Memory A n) P n) :
    NPSelectedWire.selected U D A P n valid slot (some p) =
      if scr p = some p then before U D A P n p else 0 := by
  rw [NPSelectedWire.selected_eq,PMF.map_apply,tsum_eq_single p]
  · by_cases h : scr p = some p <;> simp [h,eq_comm]
  · intro q hp
    have miss : some p ≠ scr q := by
      rcases screen_cases U A P n valid slot q with h | h
      · simp [h]
      · simp [h,Ne.symm hp]
    simp [miss]

variable {U D A P n}

/-- An opening operation that vanishes on screened trajectories may be
evaluated with the external receiver's branch probabilities. -/
theorem state_selected (discarded : ∀ (c : OwfCommit.NPGraphPreparation.Choice L) (i : Fin S.size),
    NPSelectedWire.screen U A P n valid c.1.2.val (S.index i).val = none →
      pathState L S c i = 0) :
    L.test.state = ∑ c : OwfCommit.NPGraphPreparation.Choice L, ∑ i : Fin S.size,
      ((NPSelectedWire.selected U D A P n valid c.1.2.val (some (S.index i).val)).toReal : ℂ) •
        pathState L S c i := by
  rw [state_paths L S]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  rw [selected_mass]
  rcases screen_cases U A P n valid c.1.2.val (S.index i).val with h | h
  · simp [h,discarded c i h]
  · simp [h,prefixWeight]

section Stopped

variable {base : BitProtocol} (valid : PublicStop.Rule) {size : ℕ}
  (index : Fin size ≃ (before U D A (valid.protocol base) n).support) (m : ℕ)
  (capacity : NPResponseRegisters.Capacity index m) (positive : 0 < m)

local notation "L₀" => NPResponseRegisters.length index m capacity positive
local notation "S₀" => NativeResponseSectors.sectors index m
local notation "P₀" => valid.protocol base

/-- The accepted preparation is the actual externally routed law applied
to the same conditional prover memories, including the recorded arm. -/
theorem stopped_state : (L₀).test.state =
    ∑ c : NPScreenedFactors.Choice L₀, ∑ i : Fin size,
      ((NPSelectedWire.selected U D A P₀ n valid c.1.2.val (some (index i).val)).toReal : ℂ) •
        pathState L₀ S₀ c i := by
  apply state_selected L₀ S₀ valid
  intro c i h
  simp [pathState,NPScreenedFactors.kraus_fullColumns_zero valid index m capacity positive c i h]

/-- At a fixed externally chosen slot the branch weights contain only
the two opening arms. Each surviving path acts on its actual posterior. -/
theorem atEdge_selected (e : Fin m) :
    (NPGraphPreparation.atEdge L₀ e).apply (L₀).round.density =
      ∑ i : Fin size, ((NPSelectedWire.selected U D A P₀ n valid e.val (some (index i).val)).toReal : ℂ) •
        (NPResponsePreparation.localPreparation (NPGraphPreparation.atEdge L₀ e) S₀ i).apply
          (response U A P₀ n false (index i).val).state.density := by
  refine (NPResponsePreparation.prepare_from_paths (NPGraphPreparation.atEdge L₀ e) S₀).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [selected_mass]
  rcases screen_cases U A P₀ n valid e.val (index i).val with h | h
  · rw [ite_eq_right (by simp [h])]
    simp only [ENNReal.toReal_zero,Complex.ofReal_zero,zero_smul]
    have killed : (NPResponsePreparation.localPreparation (NPGraphPreparation.atEdge L₀ e) S₀ i).apply
        (response U A P₀ n false (index i).val).state.density = 0 := by
      rw [NPResponsePreparation.localPreparation,NPResponsePreparation.afterIsometry_apply]
      exact NPScreenedFactors.atEdge_apply_zero valid index m capacity positive e i h _
    exact (congrArg (((prefixWeight (before U D A P₀ n) index i) : ℂ) • ·) killed).trans (smul_zero _)
  · simp [h,prefixWeight,NativeResponseSectors.sectors]

end Stopped

end
end OwfCommit.NPExternalPreparation
