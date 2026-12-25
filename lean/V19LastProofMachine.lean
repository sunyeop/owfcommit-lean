import V19LastProofScore

/-! Each reached serialized terminal call has the same conditional score
as the measured suffix and the addressed physical terminal experiment.
The public control, transcript and incoming state are kept fixed. -/
namespace OwfCommit.V19LastProofMachine

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix
open NativeSenderOpening ProverInstruments ProverResponseLaw V19NPStreamSource
open V19NPResidualInstrument V19NPOpeningAttack V19NPLocalScoreSum V19NPStreamGraphScore
open V19SharedOpeningProgram V19LastProofSupport
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2200

open private OwfCommit.V19OpeningTerminalExecution.terminal_eq from V19OpeningTerminalExecution
open private OwfCommit.V19OpeningRequestBudget.transport from V19OpeningRequestBudget
open private OwfCommit.V19NPNativeCompiler.rounds_pos from V19NPNativeCompiler

set_option allowUnsafeReducibility true in
attribute [local reducible] V19NPGenerator.install V19SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
  (A : Program R) (n : ℕ)
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "wire" => V19PublicTheorem.protocol key f
local notation "rule" => V19Abort.rule key f
local notation "fam" => V19NPGenerator.install (uniformFamily R) uniformGenerators
local notation "count" => V19NPGenerator.slots U gen D len A n
local notation "W" => V19UniformOpeningReduction.widths (d := d) key A n
local notation "workspace" => uniformWorkspace A n
local notation "B" => V19NPRowRegister.bounded (V19NPRowCodec.address (W).codec)
    (V19NPEncodedProgram.rowWidth U D gen len key f A n W)
local notation "T" => V19NPResponseCapacity.register fam A wire n B (workspace).responseBits
local notation "S" => V19NPRegisteredOpening.shared fam A wire n T count
local notation "last" => V19NPRegisteredOpening.terminal (m := count) fam A wire n T
local notation "failed" => V19NPStreamFailure.terminalFailure (m := count) fam A wire n T
local notation "live" => V19UniformPublicStop.live key f wire n
local notation "ref" => V19OpeningMachineSender.circuit A n D key f
local notation "raw" => V19OpeningCoinExecution.sender U D A wire n gen len
local notation "mem" => (uniformGenerators A n).memory
local notation "relevant" => Seen U D A wire n gen rule

theorem recover (x : Position ref wire n) (reach : Reached ref wire n live ((wire).rounds n) x) :
    ∃ s : Fin count, ∃ frame : Frame Message, x.control = V19OpeningLiveSend.encode n mem frame ∧
      relevant s.val frame x.transcript x.state := by
  let M := OwfCommit.V19OpeningRequestBudget.transport D key f A n
  have arrives := (reached_iff_support _ _ _ _ _ x).mp reach
  rw [M.run,PMF.mem_support_map_iff] at arrives
  obtain ⟨out,present,hit⟩ := arrives
  rcases out with _ | p
  · cases hit
  have eq : M.position p = x := Option.some.inj hit
  subst x
  rw [V19UniformPublicStop.stopping] at present
  obtain ⟨s,frame,control,seen⟩ := slot U D A wire n gen len rule
    (OwfCommit.V19NPNativeCompiler.rounds_pos key f n) p present
  refine ⟨s,frame,?_,seen⟩
  change V19OpeningMachineSender.pack n mem p.control = _
  rw [control]
  rfl

theorem local_score (x : Position ref wire n) (s : Fin count) (frame : Frame Message)
    (control : x.control = V19OpeningLiveSend.encode n mem frame)
    (seen : relevant s.val frame x.transcript x.state) (b : Bool) :
    OpeningMixture.score (localTest ref wire n x) wire n b =
      scoreMean (V19NPStreamWire.finish U A wire n frame x.transcript x.state)
        (V19OpeningTerminalExecution.terminal key f A n s b) := by
  obtain ⟨hit,outside⟩ := shape U D A wire n gen rule
    (OwfCommit.V19NPNativeCompiler.rounds_pos key f n) seen
  let failedAt := @V19OpeningCoinTerminal.guardedFailure R U A wire n count S last failed mem
  change channelScore S wire n x.transcript b
    (V19NPStreamFailure.resetFailure
      (failedAt x.transcript (V19OpeningLiveSend.parse n mem x.control))).channel x.state.density = _
  rw [control,V19OpeningLiveSend.parse_encode]
  refine (V19LastProofScore.mean U A wire n S last frame x.transcript x.state s b
    (V19NPStreamFailure.resetFailure (failedAt x.transcript (some frame))) hit outside).trans ?_
  apply scoreMean_congr
  intro o arrives
  exact OwfCommit.V19OpeningTerminalExecution.terminal_eq D key f A n s b o
    (member U D A wire n gen rule seen arrives)

end
end OwfCommit.V19LastProofMachine
