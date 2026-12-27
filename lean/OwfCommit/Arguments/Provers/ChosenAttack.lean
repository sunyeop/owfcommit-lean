import OwfCommit.Arguments.Provers.CheckpointMixture
import OwfCommit.Arguments.Provers.CheckpointOpening
import OwfCommit.Arguments.Provers.PathTranscript
import OwfCommit.Arguments.Provers.LiveDensity

/-! One physical sender for a fixed graph slot. The prefix is chosen
before the honest receiver draws its private tape, and the sender finishes
the remaining graph commitments on its reached private memory. -/
namespace OwfCommit.NPChosenAttack
open Matrix ClassicalInteraction ArgumentReduction ProverInstruments ProverResponseLaw NativeSenderOpening
open NPOpeningAttack
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open private OwfCommit.NPSelectedWire.honestSender from OwfCommit.Arguments.Provers.SelectedWire

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {base : BitProtocol} {n size : ℕ} (valid : PublicStop.Rule)
local notation "P₀" => valid.protocol base
variable (idx : Fin size ≃ (before U D A (valid.protocol base) n).support) (m : ℕ)
  (capacity : NPResponseRegisters.Capacity idx m) (positive : 0 < m)
  (generated : (U.generate A n).support.Finite)

local notation "L₀" => NPResponseRegisters.length idx m capacity positive
local notation "S₀" => (L₀).test
local notation "Frame" => NPPreEdge.Checkpoint U D A n
local notation "μ" => NPPreEdge.prior U D A P₀ n
local notation "fin" => fun e => NPPreEdge.prior_finite U D A P₀ n e generated
local notation "V₀" => NPLiveDensity.value valid idx m capacity positive

private def branch : Option Frame → Circuit
  | none => OwfCommit.NPSelectedWire.honestSender P₀ n false (fun _ => false)
  | some q => NPCheckpointOpening.sender U D A P₀ n q

local notation "B" => branch (U := U) (D := D) (A := A) (base := base) valid

private def last (e : Fin m) (q : Frame) : NPGraphSuffix.Final (HamiltonianProtocol.Commitments q.graph.vertices)
    (U.Control A n) q.dim (S₀).dim :=
  fun t c σ => NPLiveDensity.finish valid idx m capacity positive e q.statement q.graph q.repetition t c σ

private def terminal (e : Fin m) : ∀ old : Option Frame, Transcript → (B old).Control → Preparation (B old).memory (S₀).dim
  | none => fun _ _ => NPAdaptiveFinish.reject _ _
  | some q => NPCheckpointOpening.finish U D A P₀ n q S₀
      (NPCheckpointOpening.guardTerminal U D A n q S₀ (last valid idx m capacity positive e q))

def circuit (index : Fin size ≃ (before U D A P₀ n).support) (m : ℕ)
    (_capacity : NPResponseRegisters.Capacity index m) (_positive : 0 < m)
    (generated : (U.generate A n).support.Finite) (e : Fin m) : Circuit :=
  NPCheckpointMixture.circuit (μ e.val) (NPPreEdge.prior_finite U D A P₀ n e.val generated) B

def opening (e : Fin m) := NPCheckpointMixture.opening (μ e.val) ((fin) e.val) B S₀
  (terminal valid idx m capacity positive e)

private theorem none_density (e : Fin m) : preparedDensity (B none) S₀
    (restrictToTranscript (B none) S₀ (terminal valid idx m capacity positive e none)) P₀ n (valid.valid n) = 0 := by
  unfold NPOpeningAttack.preparedDensity
  apply Finset.sum_eq_zero
  intro i _
  cases h : ((NativeSenderOpening.index (B none) P₀ n (valid.valid n)) i).val with
  | none => simp [branchDensity]
  | some p =>
    have hz : ((restrictToTranscript (B none) S₀ (terminal valid idx m capacity positive e none))
        p.transcript p.control).apply p.state.density = 0 := by
      ext a b : 1
      rw [restrictToTranscript,Preparation.restrict_entry]
      simp [terminal,NPAdaptiveFinish.reject,Preparation.apply]
    simp [branchDensity,hz]

private theorem compare (e : Fin m) (q : Frame) (support : some q ∈ (μ e.val).support) :
    preparedDensity (B (some q)) S₀
      (restrictToTranscript (B (some q)) S₀ (terminal valid idx m capacity positive e (some q))) P₀ n (valid.valid n) =
      NPPathMean.mean (NPPreEdge.resume U D A P₀ n valid (some q)) (V₀ e) := by
  have sched := NPPreEdge.prior_support U D A P₀ n e.val q support
  let F := last valid idx m capacity positive e q
  apply NPCheckpointOpening.guardedPreparedDensity_eq_resume U D A P₀ n q S₀ F valid sched.2
  rintro (_ | ⟨t,c,σ⟩) _
  · rfl
  · exact (NPPathTranscript.finish_guard valid idx m capacity positive e q.statement q.graph q.repetition
        t c σ q.edge sched.1).symm

include idx in
private theorem selected_finite (slot : ℕ) : (NPSelectedWire.selected U D A P₀ n valid slot).support.Finite := by
  rw [NPSelectedWire.selected_eq,PMF.support_map]
  let : Finite (before U D A P₀ n).support := Finite.of_equiv (Fin size) idx
  exact (Set.toFinite _).image _

private theorem forget_mean (e : Fin m) :
    NPPathMean.mean ((NPSelectedWire.selected U D A P₀ n valid e.val).map NPPreEdge.forgetLive) (V₀ e) =
      NPPathMean.mean (NPSelectedWire.selected U D A P₀ n valid e.val) (V₀ e) := by
  rw [NPPathMean.map _ _ _ (selected_finite valid idx e.val)]
  apply congrArg (NPPathMean.mean _)
  funext p
  rcases p with _ | p
  · rfl
  · cases p <;> rfl

/-- The interpreted transcript guard and the real external receiver yield
the full desired cross-bit entry. No density identity or score calibration
is supplied as a premise. -/
theorem entries (e : Fin m) (rounds : 0 < (P₀).rounds n) (i j : Fin (S₀).dim) (different : (S₀).bit i ≠ (S₀).bit j) :
    preparedDensity (circuit valid idx m capacity positive generated e) S₀
      (restrictToTranscript _ S₀ (opening valid idx m capacity positive generated e)) P₀ n (valid.valid n) i j =
        ((NPGraphPreparation.atEdge L₀ e).apply (L₀).round.density) i j := by
  have pr := NPCheckpointMixture.guarded (μ e.val) ((fin) e.val) B S₀
    (terminal valid idx m capacity positive e) P₀ n (valid.valid n) rounds
  have actual := NPPathMean.bind (μ e.val) (NPPreEdge.resume U D A P₀ n valid) (V₀ e) ((fin) e.val)
    (fun q _ => NPPreEdge.resume_finite U D A P₀ n valid q)
  rw [← NPPreEdge.selected_eq,forget_mean] at actual
  refine Eq.trans ?_ (NPLiveDensity.mean_distinct_bits valid idx m capacity positive e i j different)
  apply congrArg (fun X : Operator (S₀).dim => X i j)
  refine pr.trans (Eq.trans ?_ actual.symm)
  apply NPPathMean.congr_support
  rintro (_ | q) h
  · rw [none_density,NPPreEdge.resume,NPPathMean.pure]
    rfl
  · exact compare valid idx m capacity positive e q h

end
end OwfCommit.NPChosenAttack
