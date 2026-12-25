import V19HonestProofMaximum
import V19HonestProofCalendar
import V19PublicTheorem

/-! Closed public schedule formulas for every parameter, including the exceptional initial lengths. -/
namespace OwfCommit.V19HonestProofGrid

open NativeHonestTree NativeTape NativeTape.Reader NativeTreeProtocol V19Parameters
open HonestOpening TwoPhaseCommitment
open V19HonestProofLevels
open V19HonestProofCalendar (phase exchange coins)
open V19HonestProofMaximum (maxSender)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19Grid.lengthCode from V19Grid

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (K : V19Grid.KeyWire F) (f : FunctionFamily d)

local notation "A" => V19Grid.schedule K f

def normal (n t : ℕ) := if output n 0 < n then t else 0

theorem phases (n : ℕ) :
    (A).firstRounds n = normal n (phase exchange n (d n) (V19Grid.rootPred F n+1)) ∧
    (A).secondRounds n = (A).firstRounds n := by
  by_cases h : output n 0 < n
  · let θ := V19Grid.firstVariant (N := (A).inputPred n+1) h
    have eq := V19HonestProofCalendar.clocks (d n) θ h (Nat.zero_lt_succ _)
    rw [V19Grid.firstRounds_selected K f n h θ,V19Grid.secondRounds_selected K f n h θ,
      eq.1,eq.2,V19Grid.inputPred_eq,normal,ite_eq_left h]
    exact ⟨rfl,rfl⟩
  · simp [V19Grid.schedule,OwfCommit.V19Grid.lengthCode,h,normal]

theorem treeTapes (n : ℕ) :
    (A).treeSender n = normal n (maxSender n (d n) (V19Grid.rootPred F n+1)) ∧
    (A).treeReceiver n = normal n (phase coins n (d n) (V19Grid.rootPred F n+1) +
      phase coins n (d n) (V19Grid.rootPred F n+1)) := by
  by_cases h : output n 0 < n
  · rw [V19Grid.senderMax_eq K f n h,V19Grid.receiverWidth_eq K f n h,
      V19Grid.inputPred_eq,V19HonestProofMaximum.maximum,V19Grid.normalShape,
      V19HonestProofCalendar.receiver_eq]
    simp [normal,h]
  · simpa only [normal,ite_eq_right h] using V19Grid.fallback_tape_widths K f n h

theorem variants (n : ℕ) :
    (A).componentsPred n = normal n (V19Grid.gridCount n (V19Grid.rootPred F n)-1) := by
  by_cases h : output n 0 < n
  · rw [V19Grid.componentsPred_normal K f n h,normal,ite_eq_left h]
  · simp [V19Grid.schedule,OwfCommit.V19Grid.lengthCode,h,normal]

theorem sendWidth (n : ℕ) :
    (A).copies.senderWidth n = ((A).inputPred n+1) + ((A).inputPred n+2 + (A).treeSender n) := by
  change ((A).inputPred n+1) + (((A).setup n).seedWidth + (A).treeSender n) = _
  rw [V19Grid.seedWidth]

theorem recvWidth (n : ℕ) :
    (A).copies.receiverWidth n = K.width n + (1+(A).treeReceiver n) := by
  change ((A).setup n).keyWidth + (1+(A).treeReceiver n) = _
  rw [V19Grid.keyWidth]

theorem rounds (n : ℕ) :
    (V19PublicTheorem.protocol K f).rounds n =
      if output n 0 < n then (A).copies.count n * (A).copies.span n else 1 := by
  change (if (A).normal n then (A).copies.count n * (A).copies.span n else 1) = _
  simp only [V19Grid.normal_iff]

end OwfCommit.V19HonestProofGrid
