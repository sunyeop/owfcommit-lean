import OwfCommit.Opening.TerminalCircuit.Score

/-! Each reached serialized terminal call has the same conditional score
as the measured suffix and the addressed physical terminal experiment.
The public control, transcript and incoming state are kept fixed. -/
namespace OwfCommit.TerminalCircuitMachine

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix
open NativeSenderOpening ProverInstruments ProverResponseLaw NPStreamSource
open NPResidualInstrument NPOpeningAttack NPLocalScoreSum NPStreamGraphScore
open SharedOpeningProgram TerminalCircuitSupport
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2200

open private OwfCommit.OpeningTerminalExecution.terminal_eq from OwfCommit.Opening.OpeningTerminalExecution
open private OwfCommit.OpeningRequestBudget.transport from OwfCommit.Opening.OpeningRequestBudget
open private OwfCommit.NPNativeCompiler.rounds_pos from OwfCommit.Arguments.Provers.NativeCompiler

set_option allowUnsafeReducibility true in
attribute [local reducible] NPGenerator.install SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (A : Program R) (n : ℕ)
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "wire" => PublicTheorem.protocol key f
local notation "rule" => ExchangeGrammar.rule key f
local notation "fam" => NPGenerator.install (uniformFamily R) uniformGenerators
local notation "count" => NPGenerator.slots U gen D len A n
local notation "W" => UniformOpeningReduction.widths (d := d) key A n
local notation "workspace" => uniformWorkspace A n
local notation "B" => NPRowRegister.bounded (NPRowCodec.address (W).codec)
    (NPEncodedProgram.rowWidth U D gen len key f A n W)
local notation "T" => NPResponseCapacity.register fam A wire n B (workspace).responseBits
local notation "S" => NPRegisteredOpening.shared fam A wire n T count
local notation "last" => NPRegisteredOpening.terminal (m := count) fam A wire n T
local notation "failed" => NPStreamFailure.terminalFailure (m := count) fam A wire n T
local notation "live" => UniformPublicStop.live key f wire n
local notation "ref" => OpeningMachineSender.circuit A n D key f
local notation "raw" => OpeningCoinExecution.sender U D A wire n gen len
local notation "mem" => (uniformGenerators A n).memory
local notation "relevant" => Seen U D A wire n gen rule

theorem recover (x : Position ref wire n) (reach : Reached ref wire n live ((wire).rounds n) x) :
    ∃ s : Fin count, ∃ frame : Frame Message, x.control = OpeningLiveSend.encode n mem frame ∧
      relevant s.val frame x.transcript x.state := by
  let M := OwfCommit.OpeningRequestBudget.transport D key f A n
  have arrives := (reached_iff_support _ _ _ _ _ x).mp reach
  rw [M.run,PMF.mem_support_map_iff] at arrives
  obtain ⟨out,present,hit⟩ := arrives
  rcases out with _ | p
  · cases hit
  have eq : M.position p = x := Option.some.inj hit
  subst x
  rw [UniformPublicStop.stopping] at present
  obtain ⟨s,frame,control,seen⟩ := slot U D A wire n gen len rule
    (OwfCommit.NPNativeCompiler.rounds_pos key f n) p present
  refine ⟨s,frame,?_,seen⟩
  change OpeningMachineSender.pack n mem p.control = _
  rw [control]
  rfl

theorem local_score (x : Position ref wire n) (s : Fin count) (frame : Frame Message)
    (control : x.control = OpeningLiveSend.encode n mem frame)
    (seen : relevant s.val frame x.transcript x.state) (b : Bool) :
    OpeningMixture.score (localTest ref wire n x) wire n b =
      scoreMean (NPStreamWire.finish U A wire n frame x.transcript x.state)
        (OpeningTerminalExecution.terminal key f A n s b) := by
  obtain ⟨hit,outside⟩ := shape U D A wire n gen rule
    (OwfCommit.NPNativeCompiler.rounds_pos key f n) seen
  let failedAt := @OpeningCoinTerminal.guardedFailure R U A wire n count S last failed mem
  change channelScore S wire n x.transcript b
    (NPStreamFailure.resetFailure
      (failedAt x.transcript (OpeningLiveSend.parse n mem x.control))).channel x.state.density = _
  rw [control,OpeningLiveSend.parse_encode]
  refine (TerminalCircuitScore.mean U A wire n S last frame x.transcript x.state s b
    (NPStreamFailure.resetFailure (failedAt x.transcript (some frame))) hit outside).trans ?_
  apply scoreMean_congr
  intro o arrives
  exact OwfCommit.OpeningTerminalExecution.terminal_eq D key f A n s b o
    (member U D A wire n gen rule seen arrives)

end
end OwfCommit.TerminalCircuitMachine
