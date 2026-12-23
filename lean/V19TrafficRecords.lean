import V19TrafficCalendar
import V19CompactCopies
import V19CompactPrograms

/-! Read the manuscript's copy records from the chronological traffic of
a compact sender, retaining the same receiver coins and posterior state. -/
namespace OwfCommit.V19TrafficRecords
open V19CompactOpening NativeSenderOpening V19CompactCopies
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ)

local notation "E" => V19TrafficCalendar.codec K f n
local notation "P" => V19PublicTheorem.protocol K f
local notation "alive" => V19UniformPublicStop.live K f P n

def records (h : V19PublicTraffic.History) : History K f n := pack K f n ((E).unpack h)
def traffic (h : History K f n) : V19PublicTraffic.History := (E).pack (unpack K f n 0 h)

theorem records_pack (t : Transcript) : records K f n ((E).pack t) = pack K f n t := by
  simp only [records,Codec.unpack_pack]

theorem traffic_pack (t : Transcript) : traffic K f n (pack K f n t) = (E).pack t := by
  simp only [traffic,unpack_pack]

theorem honest_records (b : Bool) (s : Bits ((P).senderCoins n)) (r : Bits ((P).receiverCoins n)) :
    records K f n (V19CompactPrograms.honest (V19TrafficCalendar.codec K f) P n b s r) =
      pack K f n ((P).honestTranscript n b s r) := by
  rw [V19CompactPrograms.honest_wire,records_pack]

variable (A : Sender V19PublicTraffic.History)
local notation "C" => toWire E A
local notation "μ" => (experiment E A P n alive).run ((P).rounds n)

def save (p : At A P n) : SavedPosition K f n C :=
  ⟨records K f n p.history,p.tape,p.control,p.state⟩

theorem recorded_run : (μ).map (Option.map (save K f n A)) = measured K f n C := by
  rw [V19CompactOpening.run,PMF.map_comp,measured]
  apply congrArg (PMF.map · _)
  funext x
  rcases x with _ | p
  · rfl
  · simp only [Function.comp_apply,Option.map_some,save,project,records_pack,savePosition]

theorem complete (fit : V19Parameters.output n 0 < n) (p : At A P n) (hit : some p ∈ (μ).support) :
    copyCount K f n (records K f n p.history) = (V19Grid.schedule K f).copies.count n ∧
      remainingWire K f n (records K f n p.history) = [] := by
  apply measured_complete K f n C fit (save K f n A p)
  rw [← recorded_run K f n A]
  rw [PMF.mem_support_map_iff]
  exact ⟨some p,hit,rfl⟩

/-- A failed packet can be read from a proposed transcript prefix even if
the collapse experiment itself returns only an abort flag. -/
theorem first_failure (t : Transcript) :
    recoverObservation K f n (packObservation K f n
      ((V19Abort.rule K f).observe n ((E).unpack ((E).pack t)))) = (V19Abort.rule K f).observe n t := by
  rw [Codec.unpack_pack]
  exact recover_observation K f n t

end
end OwfCommit.V19TrafficRecords
