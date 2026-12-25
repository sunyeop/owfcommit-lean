import V19LastProofMachine

/-! The saved graph call carries the original repetition and the exact
remaining edge schedule. Both statements survive all the live sends. -/
namespace OwfCommit.V19LastProofMetadata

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


open private OwfCommit.V19OpeningRequestBudget.initial_fields from V19OpeningRequestBudget

structure Legal (n : ℕ) (frame : Frame Message) : Prop where
  repetition : frame.repetition < SequentialSoundness.logSquaredRounds n
  tail : frame.remaining =
    (edgeOrder frame.graph.vertices).drop (V19NPStreamMixture.selectedSlot frame+1)

theorem legal (x : Position ref wire n) (reach : Reached ref wire n live ((wire).rounds n) x)
    (frame : Frame Message) (control : x.control = V19OpeningLiveSend.encode n mem frame) :
    Legal n frame := by
  let M := OwfCommit.V19OpeningRequestBudget.transport D key f A n
  have arrives := (reached_iff_support _ _ _ _ _ x).mp reach
  rw [M.run,PMF.mem_support_map_iff] at arrives
  obtain ⟨out,present,hit⟩ := arrives
  rcases out with _ | p
  · cases hit
  have same : M.position p = x := Option.some.inj hit
  subst x
  have reached := (reached_iff_support raw wire n live _ p).mpr present
  obtain ⟨k,rounds⟩ := Nat.exists_eq_succ_of_ne_zero (OwfCommit.V19NPNativeCompiler.rounds_pos key f n).ne'
  rw [V19UniformPublicStop.stopping,rounds] at reached
  obtain ⟨b,ρ,u,arrives,_,rfl,metadata⟩ :=
    V19OpeningMachineReachable.reached_boot U D A wire n gen len rule p reached
  change V19OpeningLiveSend.encode n mem u.control = V19OpeningLiveSend.encode n mem frame at control
  have eq := congrArg (V19OpeningLiveSend.parse n mem) control
  rw [V19OpeningLiveSend.parse_encode,V19OpeningLiveSend.parse_encode] at eq
  have replace := (Option.some.inj eq).symm.trans metadata
  rw [replace]
  have fields := (OwfCommit.V19OpeningRequestBudget.initial_fields D key f A n arrives).1
  obtain ⟨s,_,_,_,_,_,_,_,_,_,hit,tail⟩ :=
    V19OpeningMachineReachable.boot_checkpoint U D A wire n gen len arrives
  exact ⟨fields.round,by
    change b.remaining = (edgeOrder b.graph.vertices).drop (V19NPStreamMixture.selectedSlot b+1)
    rw [V19NPStreamMixture.selectedSlot_eq b s.val hit,tail]⟩

end
end OwfCommit.V19LastProofMetadata
