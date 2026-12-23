import V19ReversibleTransducerSchedule

/-! Physical gate counts for a transducer schedule with a four-literal output readout. -/
namespace OwfCommit.V19ReversibleOWFCost

open SimulatorCost V19ReversibleTransducerSchedule
open V19OpeningControlledGate (Word)
open V19ReversibleTransducerUncompute (uncompute_length)
open scoped BigOperators

open private OwfCommit.V19ReversibleTransducerSchedule.rounds
  OwfCommit.V19ReversibleTransducerSchedule.lastLayout
  OwfCommit.V19ReversibleTransducerSchedule.body
  OwfCommit.V19ReversibleTransducerSchedule.reverseWord from V19ReversibleTransducerSchedule

theorem compile_length {m d k : ℕ} (N : Network m d k) (fuel initBound stepBound resultBound : ℕ)
    (init : ∑ i, (N.initial i).length ≤ initBound)
    (step : ∑ i, (N.advance i).length ≤ stepBound)
    (out : ∑ i, (N.result i).length ≤ resultBound)
    (ia : ∀ i t, t ∈ N.initial i → t.literals.length ≤ 3)
    (sa : ∀ i t, t ∈ N.advance i → t.literals.length ≤ 3)
    (oa : ∀ i t, t ∈ N.result i → t.literals.length ≤ 4) :
    (compile N fuel).length ≤ 2*(70*initBound+fuel*(70*stepBound))+133*resultBound := by
  have repeated (t : ℕ) (h : t ≤ fuel) :
      (OwfCommit.V19ReversibleTransducerSchedule.rounds N fuel t h).length ≤ t*(70*stepBound) := by
    induction t with
    | zero => simp [OwfCommit.V19ReversibleTransducerSchedule.rounds]
    | succ t ih =>
      rw [OwfCommit.V19ReversibleTransducerSchedule.rounds, List.length_append, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega))
        ((V19ReversibleTransducerLogic.word_length_le_70 _ _ sa).trans (Nat.mul_le_mul_left _ step))
  have output : (V19ReversibleTransducerLogic.word
      (OwfCommit.V19ReversibleTransducerSchedule.lastLayout m d k fuel) N.result).length ≤
      133 * ∑ i, (N.result i).length := V19ReversibleTransducerLogic.word_length _ _ 4 oa
  rw [compile, show ∀ w : Word (size m d k fuel),
    OwfCommit.V19ReversibleTransducerSchedule.reverseWord w = backward w from fun _ => rfl,
    uncompute_length, OwfCommit.V19ReversibleTransducerSchedule.body, List.length_append]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    ((V19ReversibleTransducerLogic.word_length_le_70 _ _ ia).trans (Nat.mul_le_mul_left _ init))
    (repeated _ _))) (output.trans (Nat.mul_le_mul_left _ out))

end OwfCommit.V19ReversibleOWFCost
