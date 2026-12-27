import OwfCommit.Arguments.Provers.StreamMixture
import OwfCommit.Arguments.Provers.StreamGraphScore

/-! Use the selected edge in the surviving classical frame to dispatch
the terminal operation. Its score can be evaluated on the actual streamed law. -/
namespace OwfCommit.NPSlotFinish
open Matrix ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments GraphInteraction
open HamiltonianProtocol NativeSenderOpening NPStreamSource NPOpeningAttack
open NPStreamDensity NPStreamGraphScore
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open private OwfCommit.NPStreamDensity.preparedDensity_mean OwfCommit.NPStreamDensity.guarded_finish
  from OwfCommit.Arguments.Provers.StreamDensity

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (gens : U.Program → ℕ → NPGenerator.Generator R)
  (valid : PublicStop.Rule) {m : ℕ} (S : OpeningTest)
  (last : Fin m → Final (U.Control A n) S.dim)
local notation "B" => NPStreamWire.circuit U D A P n gens
local notation "slotOf" => NPStreamMixture.selectedSlot

/-- Both the fixed-slot and the uniform sender run this one controller. -/
def controller {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) : Preparation d S.dim :=
  o.elim (NPAdaptiveFinish.reject d S.dim) fun f =>
    if h : slotOf f < m then finish U A P n S (last ⟨slotOf f,h⟩) t (some f)
    else NPAdaptiveFinish.reject d S.dim

theorem density (s : Fin m) (positive : 0 < P.rounds n) :
    preparedDensity (B s.val) S (restrictToTranscript (B s.val) S (controller U A P n S last)) P n (valid.valid n) =
      NPPathMean.mean (NPStreamWire.selected U D A P n valid gens s.val)
        (value U A P n S (guardKernel S s.val (last s))) := by
  rw [← preparedDensity_eq_wire U D A P n valid gens s.val S (guardKernel S s.val (last s))]
  rw [OwfCommit.NPStreamDensity.preparedDensity_mean,OwfCommit.NPStreamDensity.preparedDensity_mean]
  apply NPPathMean.congr_support
  rintro (_ | p) present
  · rfl
  · obtain ⟨f,control,hit,outside⟩ := wire_frame U D A P n valid gens s.val positive p present
    have hs := NPStreamMixture.selectedSlot_eq f s.val hit
    have lt : slotOf f < m := hs ▸ s.isLt
    have same : (⟨slotOf f,lt⟩ : Fin m) = s := Fin.ext hs
    change ((controller U A P n S last p.transcript p.control).restrict _).apply p.state.density =
      (finish U A P n S (guardKernel S s.val (last s)) p.transcript p.control).apply p.state.density
    rw [control,controller,Option.elim_some,dite_eq_left lt,same]
    exact OwfCommit.NPStreamDensity.guarded_finish U A P n s.val S (last s) p.transcript p.state f hit outside

theorem score (s : Fin m) (positive : 0 < P.rounds n) :
    (test (install (B s.val) S (restrictToTranscript (B s.val) S (controller U A P n S last)))
      P n (valid.valid n)).signedGap P n =
      scoreMean (NPStreamWire.selected U D A P n valid gens s.val)
        (fun o => NPStreamGap.gap S P n (value U A P n S (guardKernel S s.val (last s)) o)) := by
  rw [NPStreamGap.installed,density U D A P n gens valid S last s positive]
  apply gap_mean
  rw [NPStreamWire.selected_law U D A P n valid gens s.val positive,NPSelectedWire.selected_eq,PMF.map_comp,
    PMF.support_map]
  exact (ProverResponseLaw.before_finite (NPGenerator.install U gens) D A P n (gens A n).finite).image _

end
end OwfCommit.NPSlotFinish
