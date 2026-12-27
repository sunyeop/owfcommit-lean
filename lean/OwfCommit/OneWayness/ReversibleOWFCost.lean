import OwfCommit.Machines.ReversibleTransducerSchedule

/-! Physical gate counts for a transducer schedule with a four-literal output readout. -/
namespace OwfCommit.ReversibleOWFCost

open SimulatorCost ReversibleTransducerSchedule
open OpeningControlledGate (Word)
open ReversibleTransducerUncompute (uncompute_length)
open scoped BigOperators

open private OwfCommit.ReversibleTransducerSchedule.rounds
  OwfCommit.ReversibleTransducerSchedule.lastLayout
  OwfCommit.ReversibleTransducerSchedule.body
  OwfCommit.ReversibleTransducerSchedule.reverseWord from OwfCommit.Machines.ReversibleTransducerSchedule

theorem compile_length {m d k : ℕ} (N : Network m d k) (fuel initBound stepBound resultBound : ℕ)
    (init : ∑ i, (N.initial i).length ≤ initBound)
    (step : ∑ i, (N.advance i).length ≤ stepBound)
    (out : ∑ i, (N.result i).length ≤ resultBound)
    (ia : ∀ i t, t ∈ N.initial i → t.literals.length ≤ 3)
    (sa : ∀ i t, t ∈ N.advance i → t.literals.length ≤ 3)
    (oa : ∀ i t, t ∈ N.result i → t.literals.length ≤ 4) :
    (compile N fuel).length ≤ 2*(70*initBound+fuel*(70*stepBound))+133*resultBound := by
  have repeated (t : ℕ) (h : t ≤ fuel) :
      (OwfCommit.ReversibleTransducerSchedule.rounds N fuel t h).length ≤ t*(70*stepBound) := by
    induction t with
    | zero => simp [OwfCommit.ReversibleTransducerSchedule.rounds]
    | succ t ih =>
      rw [OwfCommit.ReversibleTransducerSchedule.rounds, List.length_append, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega))
        ((ReversibleTransducerLogic.word_length_le_70 _ _ sa).trans (Nat.mul_le_mul_left _ step))
  have output : (ReversibleTransducerLogic.word
      (OwfCommit.ReversibleTransducerSchedule.lastLayout m d k fuel) N.result).length ≤
      133 * ∑ i, (N.result i).length := ReversibleTransducerLogic.word_length _ _ 4 oa
  rw [compile, show ∀ w : Word (size m d k fuel),
    OwfCommit.ReversibleTransducerSchedule.reverseWord w = backward w from fun _ => rfl,
    uncompute_length, OwfCommit.ReversibleTransducerSchedule.body, List.length_append]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    ((ReversibleTransducerLogic.word_length_le_70 _ _ ia).trans (Nat.mul_le_mul_left _ init))
    (repeated _ _))) (output.trans (Nat.mul_le_mul_left _ out))

end OwfCommit.ReversibleOWFCost
