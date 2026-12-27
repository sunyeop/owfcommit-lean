import OwfCommit.Opening.OpeningMachineSender

/-! Widths on the actual external sender wire. The reply width applies to
the last attempted exchange even if the public rule stops the execution. -/
namespace OwfCommit.OpeningExternalWidth

open ArgumentReduction ClassicalInteraction NativeSenderOpening ProverInstruments
open SharedOpeningProgram NPCodecBounds NPRowCodec
open HonestArgumentCost (Polynomial)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open private OwfCommit.NPCodecBounds.action_report from OwfCommit.Arguments.Provers.CodecBounds
open private OwfCommit.OpeningMachineSender.call from OwfCommit.Opening.OpeningMachineSender

private theorem call_width {R : Relation} (A : Program R) (n d j : ℕ) (t : Transcript)
    (control : Message) (ρ : State d) {m next : Message} {σ : State d}
    (hit : some (m,next,σ) ∈ ((OwfCommit.OpeningMachineSender.call A n d j t control).run ρ).support) :
    m.length ≤ (guarded A.observer).fuel n := by
  let input := OpeningMachineFrame.sendBytes n j t control
  change some (m,next,σ) ∈ ((OpeningMachine.dispatch A n d input).run ρ).support at hit
  rw [OpeningMachine.dispatch_run,OpeningMachine.run] at hit
  cases saved : OpeningMachine.save A.toHardware n d input with
  | none => simp [saved] at hit
  | some out =>
    rw [saved,Option.elim_some] at hit
    obtain ⟨i,report⟩ := OwfCommit.NPCodecBounds.action_report
      (out.1.measured A.toHardware n) ρ m (next,σ) hit
    exact (out.1.resume_size A.toHardware n report).1

/-- Every positive sender report is bounded by the original observer
machine clock, whether or not the opening frame has already been loaded. -/
theorem send_width {R : Relation} (A : Program R) (n d j : ℕ)
    (boot : HeavyParentInstrument.Program (Option (NPStreamSource.Frame Message)) d)
    (t : Transcript) (control : Message) (ρ : State d) {m next : Message} {σ : State d}
    (hit : some (m,next,σ) ∈ ((OpeningMachineSender.send A n d boot j t control).run ρ).support) :
    m.length ≤ (guarded A.observer).fuel n := by
  by_cases first : control = []
  · rw [OpeningMachineSender.send,ite_eq_left first,NPStreamSender.asAction_run,
      NPStreamRounds.bindLive,HeavyParentInstrument.Program.run_continueWith,PMF.map_bind,
      PMF.mem_support_bind_iff] at hit
    obtain ⟨⟨frame,state⟩,_,report⟩ := hit
    cases frame with
    | none => simp [PMF.pure_map,NPStreamRounds.read] at report
    | some frame =>
      simp only [Option.elim_some] at report
      let act := OwfCommit.OpeningMachineSender.call A n d j t (OpeningLiveSend.encode n d frame)
      have measured : ((HeavyParentInstrument.Program.send act).run state).map
          (NPStreamRounds.read NPStreamRounds.pair) = act.run state :=
        HeavyParentInstrument.Program.run_send _ _
      rw [measured] at report
      exact call_width A n d j t (OpeningLiveSend.encode n d frame) state report
  · rw [OpeningMachineSender.send,ite_eq_right first] at hit
    exact call_width A n d j t control ρ hit

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (A : Program R) (n : ℕ)

local notation "P" => PublicTheorem.protocol key f
local notation "C" => OpeningMachineSender.circuit A n D key f
local notation "live" => UniformPublicStop.live key f P n
local notation "w" => (UniformOpeningReduction.widths (d := d) key A n).message

private theorem observer_le : (guarded A.observer).fuel n ≤ w := by
  change (guarded A.observer).fuel n ≤ max ((guarded A.observer).fuel n) (HonestReplyWidth.bound key d n)
  exact le_max_left ..

private theorem receiver_le (r : Bits ((P).receiverCoins n)) (t : Transcript) (m : Message) :
    ((P).reply n r t m).length ≤ w :=
  (HonestReplyWidth.reply_length key f n r t m).trans (le_max_right ..)

theorem circuit_send_width (j : ℕ) (p : Position C P n) {m next : Message} {σ : State (C).memory}
    (hit : some (m,next,σ) ∈ (((C).send j p.transcript p.control).run p.state).support) : m.length ≤ w := by
  exact (send_width A n _ j _ p.transcript p.control p.state hit).trans (observer_le (d := d) key A n)

theorem exchange_fits (j : ℕ) (p : Position C P n) (prior : Fits w p.transcript)
    {m next : Message} {σ : State (C).memory}
    (hit : some (m,next,σ) ∈ (((C).send j p.transcript p.control).run p.state).support) :
    Fits w (exchange C P n p m) := by
  intro e member
  rcases List.mem_append.mp member with earlier | last
  · exact prior e earlier
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨circuit_send_width D key f A n j p hit,receiver_le key f A n _ _ _⟩

theorem reached_fits {j : ℕ} {p : Position C P n} (reached : Reached C P n live j p) :
    Fits w p.transcript := by
  induction reached with
  | start => simp [Fits,NativeSenderOpening.start]
  | @next j p q _ i weight arrived ih =>
    generalize result : report C P n p j i = out at arrived
    rcases out with _ | ⟨m,next,σ⟩
    · cases arrived
    · by_cases accepted : live (exchange C P n p m) = true
      · have qEq : (⟨p.tape,exchange C P n p m,next,σ⟩ : Position C P n) = q :=
          Option.some.inj (by simpa only [reply,accepted,ite_true] using arrived)
        subst q
        apply exchange_fits D key f A n j p ih
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨i,weight,result⟩
      · simp [reply,accepted] at arrived

def transcriptLimit (rounds message : ℕ) : ℕ :=
  2*(rounds+1)+1+rounds*(4*message+2)

private theorem encode_bound (t : Transcript) (rounds message : ℕ) (count : t.length ≤ rounds)
    (fits : Fits message t) : (encodeTranscript t).length ≤ transcriptLimit rounds message := by
  refine (transcript_bound t rounds message count fits).trans ?_
  have log : Nat.clog 2 (rounds+1) ≤ rounds+1 := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
  unfold transcriptLimit
  omega

theorem reached_encoded {j : ℕ} {p : Position C P n} (reached : Reached C P n live j p)
    (clock : j ≤ (P).rounds n) : (encodeTranscript p.transcript).length ≤ transcriptLimit ((P).rounds n) w := by
  exact encode_bound _ _ _ (reached.length.trans_le clock) (reached_fits D key f A n reached)

/-- Includes the attempted exchange whose observed messages cause a public
abort. The attempted exchange is bounded before the stop bit is evaluated. -/
theorem exchange_encoded {j : ℕ} {p : Position C P n} (reached : Reached C P n live j p)
    (clock : j < (P).rounds n) {m next : Message} {σ : State (C).memory}
    (hit : some (m,next,σ) ∈ (((C).send j p.transcript p.control).run p.state).support) :
    (encodeTranscript (exchange C P n p m)).length ≤ transcriptLimit ((P).rounds n) w := by
  apply encode_bound
  · simpa only [exchange,List.length_append,List.length_singleton,reached.length] using Nat.succ_le_of_lt clock
  · exact exchange_fits D key f A n j p (reached_fits D key f A n reached) hit

open private OwfCommit.NPUniformCosts.poly_const OwfCommit.NPUniformCosts.poly_add
  OwfCommit.NPUniformCosts.poly_mul from OwfCommit.Arguments.Provers.UniformCosts
open private OwfCommit.HonestTapeCost.Poly.mono from OwfCommit.Trees.HonestTapeCost
open private OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial from OwfCommit.Arguments.HonestArgumentCost

local notation "const" => OwfCommit.NPUniformCosts.poly_const
local notation "add" => OwfCommit.NPUniformCosts.poly_add
local notation "mul" => OwfCommit.NPUniformCosts.poly_mul
local notation "mono" => OwfCommit.HonestTapeCost.Poly.mono

theorem message_polynomial (keyWidth : Polynomial key.width) (hash : Polynomial F.input)
    (image : Polynomial d) : Polynomial (fun n => (UniformOpeningReduction.widths (d := d) key A n).message) := by
  have fuel : Polynomial (guarded A.observer).fuel := ⟨_,_,fun _ => le_rfl⟩
  have recipient := HonestReplyWidth.polynomial key keyWidth hash image
  refine mono (add fuel recipient) (fun n => ?_)
  exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem transcriptLimit_polynomial {rounds message : ℕ → ℕ} (clock : Polynomial rounds)
    (words : Polynomial message) : Polynomial (fun n => transcriptLimit (rounds n) (message n)) :=
  add (add (mul (const 2) (add clock (const 1))) (const 1))
    (mul clock (add (mul (const 4) words) (const 2)))

theorem protocol_transcript_polynomial (keyWidth : Polynomial key.width) (hash : Polynomial F.input)
    (image : Polynomial d) : Polynomial (fun n => transcriptLimit ((P).rounds n)
      (UniformOpeningReduction.widths (d := d) key A n).message) :=
  transcriptLimit_polynomial (OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial key f hash image).1
    (message_polynomial key A keyWidth hash image)

end
end OwfCommit.OpeningExternalWidth
