import V19ReversibleTransducerSchedule

/-! Gate counts for the physical schedule with a common bound on the number
of literals in each test. -/
namespace OwfCommit.V19LiteralPathCircuitCost

open SimulatorCost V19ReversibleTransducerSchedule
open V19OpeningControlledGate (Word)
open V19ReversibleTransducerUncompute (uncompute_length)
open scoped BigOperators

open private OwfCommit.V19ReversibleTransducerSchedule.rounds
  OwfCommit.V19ReversibleTransducerSchedule.lastLayout
  OwfCommit.V19ReversibleTransducerSchedule.body
  OwfCommit.V19ReversibleTransducerSchedule.reverseWord from V19ReversibleTransducerSchedule

abbrev gateCoefficient (arity : ℕ) : ℕ := 2*arity+(arity+1)^3

theorem sum_length_le {α : Type*} {rowCount : ℕ} (rows : Fin rowCount → List α) (perOutput : ℕ)
    (bound : ∀ i, (rows i).length ≤ perOutput) :
    (∑ i, (rows i).length) ≤ rowCount*perOutput := by
  calc
    (∑ i, (rows i).length) ≤ ∑ _ : Fin rowCount, perOutput :=
      Finset.sum_le_sum fun i _ => bound i
    _ = rowCount*perOutput := by simp

/-- Initialization and the rounds are run forward and backward. Only the
result tests run once. -/
theorem compile_length {m d k : ℕ} (N : Network m d k) (fuel arity initBound stepBound resultBound : ℕ)
    (init : ∑ i, (N.initial i).length ≤ initBound)
    (step : ∑ i, (N.advance i).length ≤ stepBound)
    (out : ∑ i, (N.result i).length ≤ resultBound)
    (ia : ∀ i t, t ∈ N.initial i → t.literals.length ≤ arity)
    (sa : ∀ i t, t ∈ N.advance i → t.literals.length ≤ arity)
    (oa : ∀ i t, t ∈ N.result i → t.literals.length ≤ arity) :
    (compile N fuel).length ≤
      2*(gateCoefficient arity*initBound+fuel*(gateCoefficient arity*stepBound))+
        gateCoefficient arity*resultBound := by
  have repeated (t : ℕ) (h : t ≤ fuel) :
      (OwfCommit.V19ReversibleTransducerSchedule.rounds N fuel t h).length ≤
        t*(gateCoefficient arity*stepBound) := by
    induction t with
    | zero => simp [OwfCommit.V19ReversibleTransducerSchedule.rounds]
    | succ t ih =>
      rw [OwfCommit.V19ReversibleTransducerSchedule.rounds, List.length_append, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega))
        ((V19ReversibleTransducerLogic.word_length _ _ arity sa).trans (Nat.mul_le_mul_left _ step))
  rw [compile, show ∀ w : Word (size m d k fuel),
    OwfCommit.V19ReversibleTransducerSchedule.reverseWord w = backward w from fun _ => rfl,
    uncompute_length, OwfCommit.V19ReversibleTransducerSchedule.body, List.length_append]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    ((V19ReversibleTransducerLogic.word_length _ _ arity ia).trans (Nat.mul_le_mul_left _ init))
    (repeated _ _)))
    ((V19ReversibleTransducerLogic.word_length _ _ arity oa).trans (Nat.mul_le_mul_left _ out))

end OwfCommit.V19LiteralPathCircuitCost
