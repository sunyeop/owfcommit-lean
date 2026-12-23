import V19OpeningExternalWidth
import V19OpeningPrefixWidth
import V19OpeningMachineReachable

/-! A polynomial envelope for the saved control at every external call in
the serialized opening sender, including executions that fail later. -/
namespace OwfCommit.V19OpeningRequestBudget
open ClassicalInteraction NativeSenderOpening ProverInstruments ArgumentReduction
open V19SharedOpeningProgram V19OpeningPrefixWidth V19OpeningMachineWidth
open HonestArgumentCost (Polynomial)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2000

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
  (A : Program R) (n : ℕ)
local notation "P" => V19PublicTheorem.protocol key f
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "W" => V19UniformOpeningReduction.widths (d := d) key A n
local notation "mem" => (uniformGenerators A n).memory
local notation "height" => V19NPGenerator.vertices U gen D len A
local notation "rowBits" => V19NPEncodedProgram.rowWidth U D gen len key f A n W
local notation "boot" => V19OpeningCoinExecution.source U D A P n gen len
local notation "raw" => V19OpeningCoinExecution.sender U D A P n gen len
local notation "sender" => V19OpeningMachineSender.circuit A n D key f
local notation "live" => V19UniformPublicStop.live key f P n

def savedLimit := frameLimit n rowBits (height n) ((height n)^2)

private def transport : V19OpeningReached.Transport raw sender P n live where
  control := V19OpeningMachineSender.pack n mem
  state := id
  initial := rfl
  start := rfl
  send j p _ := V19OpeningMachineSender.send_run A P n mem boot (uniformGenerators A n).initial
    p.state j p.transcript p.control

private theorem initial_fields {frame : V19NPStreamSource.Frame Message} {ρ : State mem}
    (arrives : (some frame,ρ) ∈ ((boot).run (uniformGenerators A n).initial).support) :
    Fields (W).codec (row mem frame) (uniformGenerators A n).width (height n)
      (SequentialSoundness.logSquaredRounds n) mem ((P).rounds n) (W).message (W).control ∧
      frame.remaining.length ≤ (height n)^2 := by
  obtain ⟨slot,sample,sampled,j,early,start,q,previous,reached,same,_,_⟩ :=
    V19OpeningMachineReachable.boot_checkpoint U D A P n gen len arrives
  have B := uniformCodecBounds (D := D) key f A n _ (fun r t m _ _ => V19HonestReplyWidth.reply_length key f n r t m)
  obtain ⟨wires⟩ := B.messages
  obtain ⟨controls⟩ := B.controls
  obtain ⟨fields,remain⟩ := local_fields U D A P n gen len W wires controls sample sampled slot.val j early start previous q reached
  have fr := congrArg Prod.fst same
  change _ = frame at fr
  rw [← fr]
  exact ⟨⟨fields.string,fields.graph,fields.round,rfl,fields.count,fields.words,fields.controller⟩,remain⟩

theorem reached_saved {j : ℕ} (p : Position sender P n) (reach : Reached sender P n live j p) :
    p.control.length ≤ savedLimit D key f A n := by
  let T := transport D key f A n
  have hit := (reached_iff_support sender P n live j p).mp reach
  rw [T.run j,PMF.mem_support_map_iff] at hit
  obtain ⟨out,supported,hp⟩ := hit
  rcases out with _ | q
  · cases hp
  · have eq : T.position q = p := Option.some.inj hp
    subst p
    have rq := (reached_iff_support raw P n live j q).mpr supported
    cases j with
    | zero =>
      cases rq
      exact Nat.zero_le _
    | succ k =>
      rw [V19UniformPublicStop.stopping] at rq
      obtain ⟨frame,ρ,u,arrives,ur,rfl,metadata⟩ :=
        V19OpeningMachineReachable.reached_boot U D A P n gen len (V19Abort.rule key f) q rq
      have ctrl := V19OpeningMachineReachable.reached_control A P n mem _ frame ρ u ur
      obtain ⟨fields,suffix⟩ := initial_fields D key f A n arrives
      let last := u.control.control
      have replaced : Fields (W).codec (row mem {frame with control := last})
          (uniformGenerators A n).width (height n) (SequentialSoundness.logSquaredRounds n) mem
          ((P).rounds n) (W).message (W).control :=
        ⟨fields.string,fields.graph,fields.round,rfl,fields.count,fields.words,ctrl⟩
      change (V19OpeningLiveSend.encode n mem u.control).length ≤ _
      rw [metadata]
      exact frame_length _ _ _ replaced.encode fields.graph suffix

open private OwfCommit.V19NPUniformCosts.poly_add OwfCommit.V19NPUniformCosts.poly_le
  OwfCommit.V19NPUniformCosts.poly_const OwfCommit.V19NPUniformCosts.poly_pow from V19NPUniformCosts
open private OwfCommit.V19NPGenerator.vertexBound from V19NPGenerator
open private OwfCommit.HonestArgumentCost.v19_public_costs from HonestArgumentCost

theorem saved_polynomial (keyWidth : Polynomial key.width) (hash : Polynomial F.input) (image : Polynomial d) :
    Polynomial (savedLimit D key f A) := by
  let v := (OwfCommit.V19NPGenerator.vertexBound U gen D len A).val
  have hv : Polynomial height := ⟨v.1+1,v.2,fun _ => le_rfl⟩
  have hrep : Polynomial SequentialSoundness.logSquaredRounds :=
    ⟨1,2,fun _ => by simpa using SequentialSoundness.logSquaredRounds_le _⟩
  have clock : Polynomial (guarded A.observer).fuel := ⟨_,_,fun _ => le_rfl⟩
  have hwire := OwfCommit.V19NPUniformCosts.poly_le
    (OwfCommit.V19NPUniformCosts.poly_add clock (V19HonestReplyWidth.polynomial key keyWidth hash image))
    (g := fun n => (V19UniformOpeningReduction.widths (d := d) key A n).message)
    (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
  have qubits : Polynomial (fun n => (sourcePhysical A.toHardware n).memoryBits) :=
    V19UniformSender.width_polynomial A.toHardware
  have memory := OwfCommit.V19NPUniformCosts.poly_le
    (OwfCommit.V19NPUniformCosts.poly_add qubits (OwfCommit.V19NPUniformCosts.poly_const 1))
    (g := fun n => Nat.clog 2 ((uniformGenerators A n).memory+1)) (fun n => by
      let b := (sourcePhysical A.toHardware n).memoryBits
      change Nat.clog 2 (2^b+1) ≤ b+1
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have h : 0 < 2^b := by positivity
      omega)
  apply frameLimit_polynomial _ hv (OwfCommit.V19NPUniformCosts.poly_pow hv 2)
  exact V19NPCodecBounds.addressWidth_polynomial (len A) hv hrep memory
    (OwfCommit.HonestArgumentCost.v19_public_costs key f hash image).1 hwire clock

def queryLimit := requestLimit n ((P).rounds n)
  (V19OpeningExternalWidth.transcriptLimit ((P).rounds n) (W).message) (savedLimit D key f A n)

/-- Bounds the actual request to the shared sender at any reached call within the protocol clock. -/
theorem reached_request {j : ℕ} (p : Position sender P n) (reach : Reached sender P n live j p)
    (clock : j ≤ (P).rounds n) :
    (V19UniformSender.Query.send n j p.transcript p.control).encode.length ≤ queryLimit D key f A n :=
  request_length _ _ _ _ clock (V19OpeningExternalWidth.reached_encoded D key f A n reach clock)
    (reached_saved D key f A n p reach)

theorem requests_polynomial (keyWidth : Polynomial key.width) (hash : Polynomial F.input)
    (image : Polynomial d) : Polynomial (queryLimit D key f A) :=
  requestLimit_polynomial (OwfCommit.HonestArgumentCost.v19_public_costs key f hash image).1
    (V19OpeningExternalWidth.v19_transcript_polynomial key f A keyWidth hash image)
    (saved_polynomial D key f A keyWidth hash image)

end
end OwfCommit.V19OpeningRequestBudget
