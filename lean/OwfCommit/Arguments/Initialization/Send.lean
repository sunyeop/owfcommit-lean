import OwfCommit.Arguments.Initialization.Allocation
import OwfCommit.Arguments.Implementation.Observe

/-! Execute one final measured send and retain its updated serialized
controller. Equality is on the joint law including the posterior memory. -/
namespace OwfCommit.ProverInitializationSend

open ClassicalInteraction ProverInstruments HamiltonianProtocol GraphInteraction
open ArgumentReduction RelationExecution
open ProverInitializationScript (History Script readout probe)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical adaptive guarded sourcePhysical
  uniformFamily uniformGenerators uniformGenerator_polynomial)
open SenderMachine (memory width)
open SharedOpening (Word report observe decodeReport statementOutput)
open NPStreamRounds (bindLive relabel)
open ArgumentImplementationPad (Correct)
open GateStreamPaddingOpening (load adaptive_eq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open NPStreamSource (Frame)
open HeavyParentInstrument.Program (run_continueWith run_pure)
open ProverInitializationRound (duration stride rounds)
open SequentialSoundness (logSquaredRounds)
open NPOnlineSchedule (decode decode_lt)
open NPGenerator (coinCount statement)
open ProverInitializationCoins (fair)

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
local notation "raw" => OpeningCoinExecution.source U D A P n gen len

open ProverInitializationAllocation (source calls slotWidth prefixSteps)
open OpeningLiveSend (encode graphQuery)
open NPStreamRounds (read pair)
open ProverInitializationChannel (channel)
open private OwfCommit.OpeningMachineSender.call OwfCommit.OpeningMachineSender.call_run
  from OwfCommit.Opening.OpeningMachineSender
open private OwfCommit.NPStreamControl.send_run OwfCommit.NPStreamControl.tagReport
  from OwfCommit.Arguments.Provers.StreamControl

abbrev Reply := Option (Message × Message)

def response (n d : ℕ) (s : Frame Message) (o : Reply) : Reply :=
  o.map fun (m,c) => (m,encode n d {s with control := c})

def external (s : Frame Message) : Script mem k Reply :=
  (channel H n k (graphQuery n mem s [])).map (response n mem s)

def trial : Script mem k Reply :=
  (source D A P n k).live (1+(1+(1+prefixSteps D A P n))) (external A n k)

theorem valid (fit : ProverInitializationAllocation.Fits D A P n k) : (trial D A P n k).Valid :=
  (ProverInitializationAllocation.valid D A P n k fit).live _
    (fun _ => (ProverInitializationChannel.valid H n k _ fit.fuel).map _)

include P in
theorem external_run (s : Frame Message) (bound : A.gates.fuel n ≤ k) (ρ : State mem) :
    ((external A n k s).run 1 ρ).map (read pair) =
      (OwfCommit.OpeningMachineSender.call A n mem 0 [] (encode n mem s)).run ρ := by
  rw [external,Script.map_run,ProverInitializationChannel.run H n k _ bound,PMF.map_comp,
    OwfCommit.OpeningMachineSender.call_run A P,
    OwfCommit.NPStreamControl.send_run,PMF.map_comp]
  let Q := NPStreamSource.send (d := mem) U A P n s [] s.control
  rw [← HeavyParentInstrument.Program.run_send Q,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext ⟨o,σ⟩
  rcases o with _ | ⟨m,c⟩ <;> rfl

theorem trial_run (fit : ProverInitializationAllocation.Fits D A P n k) (ρ : State mem) :
    ((trial D A P n k).run (calls D A P n) ρ).map (read pair) =
      (OpeningMachineSender.send A n mem raw 0 [] []).run ρ := by
  rw [trial,calls,Script.live_run,ProverInitializationAllocation.source_run _ _ _ _ _ fit,PMF.map_bind,
    OpeningMachineSender.send,ite_eq_left rfl,NPStreamSender.asAction_run,
    bindLive,run_continueWith,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext ⟨o,σ⟩
  cases o with
  | none => simp only [Option.elim_none,run_pure]
  | some s =>
    exact (external_run A P n k s fit.fuel σ).trans
      (HeavyParentInstrument.Program.run_send _ _).symm

variable {w : ℕ → ℕ} {F : NativeTargetHash.Family}
    (key : ProtocolGrid.KeyWire F) (f : FunctionFamily w)

local notation "protocol" => PublicTheorem.protocol key f

abbrev slots := slotWidth D A protocol n
abbrev steps := calls D A protocol n

def first := trial D A protocol n (slots D A n key f)

theorem first_run :
    ((first D A n key f).run (steps D A n key f) (SharedOpening.blankState 0)).map (read pair) =
      let ref := OpeningMachineSender.circuit A n D key f
      (ref.send 0 [] []).run ref.initial :=
  trial_run D A protocol n _ (ProverInitializationAllocation.fits D A protocol n) _

end
end OwfCommit.ProverInitializationSend
