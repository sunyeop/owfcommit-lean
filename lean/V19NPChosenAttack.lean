import V19NPCheckpointMixture
import V19NPCheckpointOpening
import V19NPPathTranscript
import V19NPLiveDensity

/-! One physical sender for a fixed graph slot. The prefix is chosen
before the honest receiver draws its private tape, and the sender finishes
the remaining graph commitments on its reached private memory. -/
namespace OwfCommit.V19NPChosenAttack
open Matrix ClassicalInteraction ArgumentReduction ProverInstruments ProverResponseLaw NativeSenderOpening
open V19NPOpeningAttack
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open private OwfCommit.V19NPSelectedWire.honestSender from V19NPSelectedWire

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {base : BitProtocol} {n size : ℕ} (valid : PublicStop.Rule)
local notation "P₀" => valid.protocol base
variable (idx : Fin size ≃ (before U D A (valid.protocol base) n).support) (m : ℕ)
  (capacity : V19NPResponseRegisters.Capacity idx m) (positive : 0 < m)
  (generated : (U.generate A n).support.Finite)

local notation "L₀" => V19NPResponseRegisters.length idx m capacity positive
local notation "S₀" => (L₀).test
local notation "Frame" => V19NPPreEdge.Checkpoint U D A n
local notation "μ" => V19NPPreEdge.prior U D A P₀ n
local notation "fin" => fun e => V19NPPreEdge.prior_finite U D A P₀ n e generated
local notation "V₀" => V19NPLiveDensity.value valid idx m capacity positive

private def branch : Option Frame → Circuit
  | none => OwfCommit.V19NPSelectedWire.honestSender P₀ n false (fun _ => false)
  | some q => V19NPCheckpointOpening.sender U D A P₀ n q

local notation "B" => branch (U := U) (D := D) (A := A) (base := base) valid

private def last (e : Fin m) (q : Frame) : V19NPGraphSuffix.Final (HamiltonianProtocol.Commitments q.graph.vertices)
    (U.Control A n) q.dim (S₀).dim :=
  fun t c σ => V19NPLiveDensity.finish valid idx m capacity positive e q.statement q.graph q.repetition t c σ

private def terminal (e : Fin m) : ∀ old : Option Frame, Transcript → (B old).Control → Preparation (B old).memory (S₀).dim
  | none => fun _ _ => V19NPAdaptiveFinish.reject _ _
  | some q => V19NPCheckpointOpening.finish U D A P₀ n q S₀
      (V19NPCheckpointOpening.guardTerminal U D A n q S₀ (last valid idx m capacity positive e q))

def circuit (index : Fin size ≃ (before U D A P₀ n).support) (m : ℕ)
    (_capacity : V19NPResponseRegisters.Capacity index m) (_positive : 0 < m)
    (generated : (U.generate A n).support.Finite) (e : Fin m) : Circuit :=
  V19NPCheckpointMixture.circuit (μ e.val) (V19NPPreEdge.prior_finite U D A P₀ n e.val generated) B

def opening (e : Fin m) := V19NPCheckpointMixture.opening (μ e.val) ((fin) e.val) B S₀
  (terminal valid idx m capacity positive e)

private theorem none_density (e : Fin m) : preparedDensity (B none) S₀
    (restrictToTranscript (B none) S₀ (terminal valid idx m capacity positive e none)) P₀ n (valid.valid n) = 0 := by
  unfold V19NPOpeningAttack.preparedDensity
  apply Finset.sum_eq_zero
  intro i _
  cases h : ((NativeSenderOpening.index (B none) P₀ n (valid.valid n)) i).val with
  | none => simp [branchDensity]
  | some p =>
    have hz : ((restrictToTranscript (B none) S₀ (terminal valid idx m capacity positive e none))
        p.transcript p.control).apply p.state.density = 0 := by
      ext a b : 1
      rw [restrictToTranscript,Preparation.restrict_entry]
      simp [terminal,V19NPAdaptiveFinish.reject,Preparation.apply]
    simp [branchDensity,hz]

private theorem compare (e : Fin m) (q : Frame) (support : some q ∈ (μ e.val).support) :
    preparedDensity (B (some q)) S₀
      (restrictToTranscript (B (some q)) S₀ (terminal valid idx m capacity positive e (some q))) P₀ n (valid.valid n) =
      V19NPPathMean.mean (V19NPPreEdge.resume U D A P₀ n valid (some q)) (V₀ e) := by
  have sched := V19NPPreEdge.prior_support U D A P₀ n e.val q support
  let F := last valid idx m capacity positive e q
  apply V19NPCheckpointOpening.guardedPreparedDensity_eq_resume U D A P₀ n q S₀ F valid sched.2
  rintro (_ | ⟨t,c,σ⟩) _
  · rfl
  · exact (V19NPPathTranscript.finish_guard valid idx m capacity positive e q.statement q.graph q.repetition
        t c σ q.edge sched.1).symm

include idx in
private theorem selected_finite (slot : ℕ) : (V19NPSelectedWire.selected U D A P₀ n valid slot).support.Finite := by
  rw [V19NPSelectedWire.selected_eq,PMF.support_map]
  let : Finite (before U D A P₀ n).support := Finite.of_equiv (Fin size) idx
  exact (Set.toFinite _).image _

private theorem forget_mean (e : Fin m) :
    V19NPPathMean.mean ((V19NPSelectedWire.selected U D A P₀ n valid e.val).map V19NPPreEdge.forgetLive) (V₀ e) =
      V19NPPathMean.mean (V19NPSelectedWire.selected U D A P₀ n valid e.val) (V₀ e) := by
  rw [V19NPPathMean.map _ _ _ (selected_finite valid idx e.val)]
  apply congrArg (V19NPPathMean.mean _)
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
        ((V19NPGraphPreparation.atEdge L₀ e).apply (L₀).round.density) i j := by
  have pr := V19NPCheckpointMixture.guarded (μ e.val) ((fin) e.val) B S₀
    (terminal valid idx m capacity positive e) P₀ n (valid.valid n) rounds
  have actual := V19NPPathMean.bind (μ e.val) (V19NPPreEdge.resume U D A P₀ n valid) (V₀ e) ((fin) e.val)
    (fun q _ => V19NPPreEdge.resume_finite U D A P₀ n valid q)
  rw [← V19NPPreEdge.selected_eq,forget_mean] at actual
  refine Eq.trans ?_ (V19NPLiveDensity.mean_distinct_bits valid idx m capacity positive e i j different)
  apply congrArg (fun X : Operator (S₀).dim => X i j)
  refine pr.trans (Eq.trans ?_ actual.symm)
  apply V19NPPathMean.congr_support
  rintro (_ | q) h
  · rw [none_density,V19NPPreEdge.resume,V19NPPathMean.pure]
    rfl
  · exact compare valid idx m capacity positive e q h

end
end OwfCommit.V19NPChosenAttack
