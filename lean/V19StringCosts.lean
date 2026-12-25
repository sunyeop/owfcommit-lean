import V19StringDecay
import V19HonestProofTiming

/-! Honest resource bounds for a sequence of bit commitments. -/
namespace OwfCommit.V19String

open V19RoutineProofGrowth (Poly const)
open V19RoutineProofTrace (record)
open V19HonestProofRuntime (Called)
open V19HonestProofTiming (Protocol Charged)
open HonestArgumentCost (LocalCosts)

variable {P : BitProtocol} {m : ℕ → ℕ}

/-- One common bound includes round counts, random bits, encoded histories
and machine time for both parties over the whole string. -/
def honestBudget (E : Protocol P) (K : LocalCosts P) (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  m n * (P.rounds n + P.senderCoins n + P.receiverCoins n + E.scale.extent n +
    (P.rounds n + 1) * (K.send n + K.reply n + K.opening n + K.verify n))

/-- Each round uses one send and one reply. Each position ends with one
opening and one verification. The sum charges the actual encoded histories
and the local time allowances for precisely these calls. -/
def Efficient (P : BitProtocol) (m : ℕ → ℕ) : Prop :=
  Generated m ∧ ∃ (E : Protocol P) (K : LocalCosts P),
    Charged E K ∧ Poly id (honestBudget E K m) ∧
    ∀ n (b : Bits (m n)) (s : Fin (m n) → Bits (P.senderCoins n))
        (r : Fin (m n) → Bits (P.receiverCoins n)),
      let t := fun i => P.honestTranscript n (b i) (s i) (r i)
      (∀ i, (t i).length = P.rounds n ∧
        (∀ j : Fin (P.rounds n),
          let p := (t i).take j.val
          let w := P.send n (b i) (s i) p
          Called E.code.send n p (b i) (List.ofFn (s i)) [] w (K.send n) ∧
          Called E.code.reply n p false (List.ofFn (r i)) w (P.reply n (r i) p w) (K.reply n)) ∧
        let v := P.openBit n (b i) (s i) (t i)
        Called E.code.opening n (t i) (b i) (List.ofFn (s i)) [] v (K.opening n) ∧
        Called E.code.verify n (t i) (b i) [] v [P.verify n (t i) (b i) v] (K.verify n)) ∧
      (∑ i, ((t i).length + P.senderCoins n + P.receiverCoins n + (record (t i)).length +
        ((t i).length * (K.send n + K.reply n) + K.opening n + K.verify n))) ≤
          honestBudget E K m n

theorem efficient (eff : V19HonestProofTiming.Efficient P) (M : Generated m) :
    Efficient P m := by
  obtain ⟨E⟩ := eff
  let K := E.costs (fun _ => 0) (const id 0)
  have H : Charged E K := V19HonestProofTiming.charged E _ (const id 0)
  refine ⟨M, E, K, H, ?_, ?_⟩
  · have L : Poly id m := length_poly M
    have D := ((E.scale.rounds.add E.scale.sender).add E.scale.receiver).add E.scale.polynomial
    exact L.mul (D.add ((E.scale.rounds.add (const id 1)).mul K.callsPolynomial))
  intro n b s r t
  constructor
  · intro i
    have calls := V19HonestProofTiming.honest E H n (b i) (s i) (r i)
    exact ⟨V19HonestProofScale.length .., fun j => calls.1 j.val, calls.2⟩
  · have copies (x : ℕ) : m n * x = ∑ _ : Fin (m n), x := by simp
    rw [honestBudget, copies]
    apply Finset.sum_le_sum
    intro i _
    rw [show (t i).length = P.rounds n from V19HonestProofScale.length ..]
    apply Nat.add_le_add (Nat.add_le_add_left (E.scale.history n (b i) (s i) (r i)) _)
    rw [Nat.succ_mul]
    simp only [Nat.mul_add]
    omega

end OwfCommit.V19String
