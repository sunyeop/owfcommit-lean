import OwfCommit.Opening.TerminalCircuit.Support

/-! Reduce a single local opening to the conditional mean of its suffix
terminal scores. Includes the failure instrument and the transcript guard
used by the reference sender. -/
namespace OwfCommit.TerminalCircuitScore

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix
open NativeSenderOpening ProverInstruments ProverResponseLaw NPStreamSource
open NPResidualInstrument NPOpeningAttack NPLocalScoreSum NPStreamGraphScore
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

open private OwfCommit.NPResidualInstrument.score_from_live from OwfCommit.Arguments.Provers.ResidualInstrument
open private OwfCommit.NPOpeningAttack.mask from OwfCommit.Arguments.Provers.OpeningAttack
open private OwfCommit.NPStreamDensity.guarded_finish OwfCommit.NPStreamDensity.finish_law
  OwfCommit.NPStreamDensity.program_finite from OwfCommit.Arguments.Provers.StreamDensity
open private OwfCommit.OpeningTerminalExecution.score_mean from OwfCommit.Opening.OpeningTerminalExecution

theorem guarded {d : ℕ} (S : OpeningTest) (P : BitProtocol) (n : ℕ) (b : Bool)
    (t : Transcript) (K : Preparation d S.dim)
    (F : Failure (K.restrict (fun i => S.transcript i = t))) (σ : Operator d) :
    channelScore S P n t b F.channel σ =
      scoreOn S P n b ((K.restrict (fun i => S.transcript i = t)).apply σ) := by
  let ρ := (K.restrict (fun i => S.transcript i = t)).apply σ
  rw [OwfCommit.NPResidualInstrument.score_from_live P n t b F.channel σ ρ (F.live_entry σ)]
  refine congrArg (fun M => (S.effect * M).trace.re) ?_
  ext i j : 1
  by_cases hi : S.transcript i = t <;> by_cases hj : S.transcript j = t
  all_goals
    cases b <;> simp [OwfCommit.NPOpeningAttack.mask,ρ,Preparation.restrict_entry,
      NPLocalOpening.screened,EdgeDephasing.selection,XorHybrid.dephase,hi,hj,Bool.and_assoc]
  all_goals cases S.bit i <;> cases S.bit j <;> simp_all

section Suffix

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
  {m : ℕ} (S : OpeningTest) (last : Fin m → NPStreamDensity.Final (U.Control A n) S.dim)
  {d : ℕ} (frame : Frame (U.Control A n)) (t : Transcript) (ρ : State d)
  (s : Fin m) (b : Bool)

local notation "ending" => @OpeningCoinTerminal.controller R U A P n m S last d t (some frame)
local notation "guard" => NPStreamDensity.guardKernel S s.val (last s)
local notation "law" => NPStreamWire.finish U A P n frame t ρ

theorem finite : (law).support.Finite := by
  rw [NPStreamWire.finish,PMF.support_map]
  exact (OwfCommit.NPStreamDensity.program_finite _ _).image _

theorem mean (F : Failure ((ending).restrict (fun i => S.transcript i = t)))
    (hit : (edgeOrder frame.graph.vertices)[s.val]? = some frame.edge)
    (outside : frame.edge ∉ frame.remaining) :
    channelScore S P n t b F.channel ρ.density =
      scoreMean law (fun o => scoreOn S P n b (NPStreamDensity.value U A P n S guard o)) := by
  have hs := NPStreamMixture.selectedSlot_eq frame s.val hit
  have lt : NPStreamMixture.selectedSlot frame < m := hs ▸ s.isLt
  have same : (⟨NPStreamMixture.selectedSlot frame,lt⟩ : Fin m) = s := Fin.ext hs
  rw [guarded S P n b t ending F ρ.density,
    OpeningCoinTerminal.controller_restrict_apply,
    NPSlotFinish.controller,Option.elim_some,dite_eq_left lt,same,
    OwfCommit.NPStreamDensity.guarded_finish U A P n s.val S (last s) t ρ frame hit outside,
    OwfCommit.NPStreamDensity.finish_law U A P n S guard t frame ρ]
  exact OwfCommit.OpeningTerminalExecution.score_mean _ _ _ _ _ _ (finite U A P n frame t ρ)

end Suffix

end
end OwfCommit.TerminalCircuitScore
