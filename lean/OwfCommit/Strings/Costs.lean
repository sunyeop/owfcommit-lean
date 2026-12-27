import OwfCommit.Strings.Decay
import OwfCommit.Protocol.HonestImplementation.Timing

/-! Honest resource bounds for a sequence of bit commitments. -/
namespace OwfCommit.StringCommitment

open WordAlgorithmGrowth (Poly const)
open WordAlgorithmTrace (record)
open HonestImplementationRuntime (Called)
open HonestImplementationTiming (Protocol Charged)
open HonestArgumentCost (LocalCosts)

variable {P : BitProtocol} {m : ℕ → ℕ}

/-- One common bound includes round counts, random bits, encoded histories
and machine time for both parties over the whole string. -/
def honestBudget (E : Protocol P) (K : LocalCosts P) (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  m n * (P.rounds n + P.senderCoins n + P.receiverCoins n + E.scale.extent n +
    (P.rounds n + 1) * (K.send n + K.reply n + K.opening n + K.verify n))

/-- Honest execution with a generated session count and a polynomial
bound on the aggregate cost. For every choice of tapes, charge send and
reply in each round, opening and verification once per bit, and the sizes
of the tapes and encoded histories. -/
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

/-- Reuse the bit protocol's machines and per-call time bounds at every
position. The generated length keeps their total cost polynomial. -/
theorem efficient (eff : HonestImplementationTiming.Efficient P) (M : Generated m) :
    Efficient P m := by
  obtain ⟨E⟩ := eff
  let K := E.costs (fun _ => 0) (const id 0)
  have H : Charged E K := HonestImplementationTiming.charged E _ (const id 0)
  refine ⟨M, E, K, H, ?_, ?_⟩
  · have L : Poly id m := length_poly M
    have D := ((E.scale.rounds.add E.scale.sender).add E.scale.receiver).add E.scale.polynomial
    exact L.mul (D.add ((E.scale.rounds.add (const id 1)).mul K.callsPolynomial))
  intro n b s r t
  constructor
  · intro i
    have calls := HonestImplementationTiming.honest E H n (b i) (s i) (r i)
    exact ⟨HonestImplementationScale.length .., fun j => calls.1 j.val, calls.2⟩
  · have copies (x : ℕ) : m n * x = ∑ _ : Fin (m n), x := by simp
    rw [honestBudget, copies]
    apply Finset.sum_le_sum
    intro i _
    rw [show (t i).length = P.rounds n from HonestImplementationScale.length ..]
    apply Nat.add_le_add (Nat.add_le_add_left (E.scale.history n (b i) (s i) (r i)) _)
    rw [Nat.succ_mul]
    simp only [Nat.mul_add]
    omega

end OwfCommit.StringCommitment
