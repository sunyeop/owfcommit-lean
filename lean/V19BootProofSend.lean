import V19BootProofAllocation
import V19BridgeProofObserve

/-! Execute one final measured send and retain its updated serialized
controller. Equality is on the joint law including the posterior memory. -/
namespace OwfCommit.V19BootProofSend

open ClassicalInteraction ProverInstruments HamiltonianProtocol GraphInteraction
open ArgumentReduction RelationExecution
open V19BootProofScript (History Script readout probe)
open V19SharedOpeningProgram (Hardware Query Program adaptivePhysical adaptive guarded sourcePhysical
  uniformFamily uniformGenerators uniformGenerator_polynomial)
open V19UniformSender (memory width)
open V19SharedOpening (Word report observe decodeReport statementOutput)
open V19NPStreamRounds (bindLive relabel)
open V19BridgeProofPad (Correct)
open V19GateStreamPaddingOpening (load adaptive_eq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open V19NPStreamSource (Frame)
open V19HeavyParentInstrument.Program (run_continueWith run_pure)
open V19BootProofRound (duration stride rounds)
open SequentialSoundness (logSquaredRounds)
open V19NPOnlineSchedule (decode decode_lt)
open V19NPGenerator (coinCount statement)
open V19BootProofCoins (fair)

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (A : Program R) (P : BitProtocol) (n k : ℕ)
local notation "H" => A.toHardware
local notation "pbits" => width H n
local notation "mem" => memory H n
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "cc" => coinCount U gen D len A n
local notation "time" => logSquaredRounds n
local notation "raw" => V19OpeningCoinExecution.source U D A P n gen len

open V19BootProofAllocation (source calls slotWidth prefixSteps)
open V19OpeningLiveSend (encode graphQuery)
open V19NPStreamRounds (read pair)
open V19BootProofChannel (channel)
open private OwfCommit.V19OpeningMachineSender.call OwfCommit.V19OpeningMachineSender.call_run
  from V19OpeningMachineSender
open private OwfCommit.V19NPStreamControl.send_run OwfCommit.V19NPStreamControl.tagReport
  from V19NPStreamControl

abbrev Reply := Option (Message × Message)

def response (n d : ℕ) (s : Frame Message) (o : Reply) : Reply :=
  o.map fun (m,c) => (m,encode n d {s with control := c})

def external (s : Frame Message) : Script mem k Reply :=
  (channel H n k (graphQuery n mem s [])).map (response n mem s)

def trial : Script mem k Reply :=
  (source D A P n k).live (1+(1+(1+prefixSteps D A P n))) (external A n k)

theorem valid (fit : V19BootProofAllocation.Fits D A P n k) : (trial D A P n k).Valid :=
  (V19BootProofAllocation.valid D A P n k fit).live _
    (fun _ => (V19BootProofChannel.valid H n k _ fit.fuel).map _)

include P in
theorem external_run (s : Frame Message) (bound : A.gates.fuel n ≤ k) (ρ : State mem) :
    ((external A n k s).run 1 ρ).map (read pair) =
      (OwfCommit.V19OpeningMachineSender.call A n mem 0 [] (encode n mem s)).run ρ := by
  rw [external,Script.map_run,V19BootProofChannel.run H n k _ bound,PMF.map_comp,
    OwfCommit.V19OpeningMachineSender.call_run A P,
    OwfCommit.V19NPStreamControl.send_run,PMF.map_comp]
  let Q := V19NPStreamSource.send (d := mem) U A P n s [] s.control
  rw [← V19HeavyParentInstrument.Program.run_send Q,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext ⟨o,σ⟩
  rcases o with _ | ⟨m,c⟩ <;> rfl

theorem trial_run (fit : V19BootProofAllocation.Fits D A P n k) (ρ : State mem) :
    ((trial D A P n k).run (calls D A P n) ρ).map (read pair) =
      (V19OpeningMachineSender.send A n mem raw 0 [] []).run ρ := by
  rw [trial,calls,Script.live_run,V19BootProofAllocation.source_run _ _ _ _ _ fit,PMF.map_bind,
    V19OpeningMachineSender.send,ite_eq_left rfl,V19NPStreamSender.asAction_run,
    bindLive,run_continueWith,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext ⟨o,σ⟩
  cases o with
  | none => simp only [Option.elim_none,run_pure]
  | some s =>
    exact (external_run A P n k s fit.fuel σ).trans
      (V19HeavyParentInstrument.Program.run_send _ _).symm

variable {w : ℕ → ℕ} {F : NativeTargetHash.Family}
    (key : V19Grid.KeyWire F) (f : FunctionFamily w)

local notation "protocol" => V19PublicTheorem.protocol key f

abbrev slots := slotWidth D A protocol n
abbrev steps := calls D A protocol n

def first := trial D A protocol n (slots D A n key f)

theorem first_run :
    ((first D A n key f).run (steps D A n key f) (V19SharedOpening.blankState 0)).map (read pair) =
      let ref := V19OpeningMachineSender.circuit A n D key f
      (ref.send 0 [] []).run ref.initial :=
  trial_run D A protocol n _ (V19BootProofAllocation.fits D A protocol n) _

end
end OwfCommit.V19BootProofSend
