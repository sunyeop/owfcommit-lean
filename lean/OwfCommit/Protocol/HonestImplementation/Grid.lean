import OwfCommit.Protocol.HonestImplementation.Maximum
import OwfCommit.Protocol.HonestImplementation.Calendar
import OwfCommit.Protocol.PublicTheorem

/-! Closed public schedule formulas for every parameter, including the exceptional initial lengths. -/
namespace OwfCommit.HonestImplementationGrid

open NativeHonestTree NativeTape NativeTape.Reader NativeTreeProtocol ThresholdParameters
open HonestOpening TwoPhaseCommitment
open HonestImplementationLevels
open HonestImplementationCalendar (phase exchange coins)
open HonestImplementationMaximum (maxSender)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ProtocolGrid.lengthCode from OwfCommit.Trees.ProtocolGrid

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

local notation "A" => ProtocolGrid.schedule K f

def normal (n t : ℕ) := if output n 0 < n then t else 0

theorem phases (n : ℕ) :
    (A).firstRounds n = normal n (phase exchange n (d n) (ProtocolGrid.rootPred F n+1)) ∧
    (A).secondRounds n = (A).firstRounds n := by
  by_cases h : output n 0 < n
  · let θ := ProtocolGrid.firstVariant (N := (A).inputPred n+1) h
    have eq := HonestImplementationCalendar.clocks (d n) θ h (Nat.zero_lt_succ _)
    rw [ProtocolGrid.firstRounds_selected K f n h θ,ProtocolGrid.secondRounds_selected K f n h θ,
      eq.1,eq.2,ProtocolGrid.inputPred_eq,normal,ite_eq_left h]
    exact ⟨rfl,rfl⟩
  · simp [ProtocolGrid.schedule,OwfCommit.ProtocolGrid.lengthCode,h,normal]

theorem treeTapes (n : ℕ) :
    (A).treeSender n = normal n (maxSender n (d n) (ProtocolGrid.rootPred F n+1)) ∧
    (A).treeReceiver n = normal n (phase coins n (d n) (ProtocolGrid.rootPred F n+1) +
      phase coins n (d n) (ProtocolGrid.rootPred F n+1)) := by
  by_cases h : output n 0 < n
  · rw [ProtocolGrid.senderMax_eq K f n h,ProtocolGrid.receiverWidth_eq K f n h,
      ProtocolGrid.inputPred_eq,HonestImplementationMaximum.maximum,ProtocolGrid.normalShape,
      HonestImplementationCalendar.receiver_eq]
    simp [normal,h]
  · simpa only [normal,ite_eq_right h] using ProtocolGrid.fallback_tape_widths K f n h

theorem variants (n : ℕ) :
    (A).componentsPred n = normal n (ProtocolGrid.gridCount n (ProtocolGrid.rootPred F n)-1) := by
  by_cases h : output n 0 < n
  · rw [ProtocolGrid.componentsPred_normal K f n h,normal,ite_eq_left h]
  · simp [ProtocolGrid.schedule,OwfCommit.ProtocolGrid.lengthCode,h,normal]

theorem sendWidth (n : ℕ) :
    (A).copies.senderWidth n = ((A).inputPred n+1) + ((A).inputPred n+2 + (A).treeSender n) := by
  change ((A).inputPred n+1) + (((A).setup n).seedWidth + (A).treeSender n) = _
  rw [ProtocolGrid.seedWidth]

theorem recvWidth (n : ℕ) :
    (A).copies.receiverWidth n = K.width n + (1+(A).treeReceiver n) := by
  change ((A).setup n).keyWidth + (1+(A).treeReceiver n) = _
  rw [ProtocolGrid.keyWidth]

theorem rounds (n : ℕ) :
    (PublicTheorem.protocol K f).rounds n =
      if output n 0 < n then (A).copies.count n * (A).copies.span n else 1 := by
  change (if (A).normal n then (A).copies.count n * (A).copies.span n else 1) = _
  simp only [ProtocolGrid.normal_iff]

end OwfCommit.HonestImplementationGrid
