import OwfCommit.Opening.TerminalCircuit.Machine

/-! The saved graph call carries the original repetition and the exact
remaining edge schedule. Both statements survive all the live sends. -/
namespace OwfCommit.TerminalCircuitMetadata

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


open private OwfCommit.OpeningRequestBudget.initial_fields from OwfCommit.Opening.OpeningRequestBudget

structure Legal (n : ℕ) (frame : Frame Message) : Prop where
  repetition : frame.repetition < SequentialSoundness.logSquaredRounds n
  tail : frame.remaining =
    (edgeOrder frame.graph.vertices).drop (NPStreamMixture.selectedSlot frame+1)

theorem legal (x : Position ref wire n) (reach : Reached ref wire n live ((wire).rounds n) x)
    (frame : Frame Message) (control : x.control = OpeningLiveSend.encode n mem frame) :
    Legal n frame := by
  let M := OwfCommit.OpeningRequestBudget.transport D key f A n
  have arrives := (reached_iff_support _ _ _ _ _ x).mp reach
  rw [M.run,PMF.mem_support_map_iff] at arrives
  obtain ⟨out,present,hit⟩ := arrives
  rcases out with _ | p
  · cases hit
  have same : M.position p = x := Option.some.inj hit
  subst x
  have reached := (reached_iff_support raw wire n live _ p).mpr present
  obtain ⟨k,rounds⟩ := Nat.exists_eq_succ_of_ne_zero (OwfCommit.NPNativeCompiler.rounds_pos key f n).ne'
  rw [UniformPublicStop.stopping,rounds] at reached
  obtain ⟨b,ρ,u,arrives,_,rfl,metadata⟩ :=
    OpeningMachineReachable.reached_boot U D A wire n gen len rule p reached
  change OpeningLiveSend.encode n mem u.control = OpeningLiveSend.encode n mem frame at control
  have eq := congrArg (OpeningLiveSend.parse n mem) control
  rw [OpeningLiveSend.parse_encode,OpeningLiveSend.parse_encode] at eq
  have replace := (Option.some.inj eq).symm.trans metadata
  rw [replace]
  have fields := (OwfCommit.OpeningRequestBudget.initial_fields D key f A n arrives).1
  obtain ⟨s,_,_,_,_,_,_,_,_,_,hit,tail⟩ :=
    OpeningMachineReachable.boot_checkpoint U D A wire n gen len arrives
  exact ⟨fields.round,by
    change b.remaining = (edgeOrder b.graph.vertices).drop (NPStreamMixture.selectedSlot b+1)
    rw [NPStreamMixture.selectedSlot_eq b s.val hit,tail]⟩

end
end OwfCommit.TerminalCircuitMetadata
