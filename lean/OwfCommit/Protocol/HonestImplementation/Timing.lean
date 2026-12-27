import OwfCommit.Protocol.HonestImplementation.Runtime

/-!
# Running times of the honest commitment programs

The four classical programs send a message, reply, produce an opening and verify it.
Their time bounds apply along every honest history. The reply bound also applies on live
histories with an admissible sender message.
-/
namespace OwfCommit.HonestImplementationTiming

open StackProgramCode StackProgramCompose WordAlgorithmGrowth
open WordAlgorithmTrace (record)
open HonestImplementationWire (RunsOn Implementation encode_len)
open UniformWordMachine (Machine Result)
open HonestImplementationScale (Scale LiveScale)
open HonestArgumentCost (LocalCosts Polynomial)
open HonestImplementationRuntime (base allowance full poly_base poly_full poly_volume volume Called)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Implementations of the four operations together with polynomial size bounds on their
inputs. -/
structure Protocol (P : BitProtocol) where
  code : Implementation P
  scale : Scale P

/-- The protocol admits fixed classical implementations and the input bounds used to charge
their calls. -/
def Efficient (P : BitProtocol) := Nonempty (Protocol P)

variable {P : BitProtocol} (E : Protocol P)

/-- Derive a bound for each operation from its machine clock and input size. The graph
protocol accounts separately for permutation arithmetic. -/
def Protocol.costs (E : Protocol P) (perm : ℕ → ℕ) (ok : Poly id perm) : LocalCosts P where
  send n := volume E.code.send (base E.scale n)
  reply n := volume E.code.reply (full E.scale E.code n)
  opening n := volume E.code.opening (base E.scale n)
  verify n := volume E.code.verify (full E.scale E.code n)
  permutationArithmetic := perm
  callsPolynomial := by
    have S := poly_volume E.code.send (poly_base E.scale)
    have R := poly_volume E.code.reply (poly_full E.scale E.code)
    have O := poly_volume E.code.opening (poly_base E.scale)
    have V := poly_volume E.code.verify (poly_full E.scale E.code)
    exact ((S.add R).add O).add V
  permutationPolynomial := ok

/-- For every history and input satisfying the size bounds, each program produces the value
prescribed by the bit protocol within the corresponding time allowance. -/
structure Charged (E : Protocol P) (K : LocalCosts P) : Prop where
  send : ∀ n t b s, (record t).length ≤ E.scale.extent n →
    Called E.code.send n t b (List.ofFn s) [] (P.send n b s t) (K.send n)
  reply : ∀ n t r (m : Word), (record t).length ≤ E.scale.extent n →
    m.length ≤ allowance E.scale E.code n →
    Called E.code.reply n t false (List.ofFn r) m (P.reply n r t m) (K.reply n)
  opening : ∀ n t b s, (record t).length ≤ E.scale.extent n →
    Called E.code.opening n t b (List.ofFn s) [] (P.openBit n b s t) (K.opening n)
  verify : ∀ n t b (w : Word), (record t).length ≤ E.scale.extent n →
    w.length ≤ allowance E.scale E.code n →
    Called E.code.verify n t b [] w [P.verify n t b w] (K.verify n)

theorem charged (perm : ℕ → ℕ) (ok : Poly id perm) : Charged E (E.costs perm ok) :=
  ⟨fun n t b s h => (HonestImplementationRuntime.send E.scale E.code n t b s h).1,
    HonestImplementationRuntime.reply E.scale E.code,
    fun n t b s h => (HonestImplementationRuntime.opening E.scale E.code n t b s h).1,
    HonestImplementationRuntime.verify E.scale E.code⟩

/-- On every pair of honest tapes the time bounds cover all prefix exchanges, the opening
and its verification. -/
theorem honest {K : LocalCosts P} (H : Charged E K)
    (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n)) (r : Bits (P.receiverCoins n)) :
    let t := P.honestTranscript n b s r
    (∀ i, let p := t.take i
          let m := P.send n b s p
          Called E.code.send n p b (List.ofFn s) [] m (K.send n) ∧
          Called E.code.reply n p false (List.ofFn r) m (P.reply n r p m) (K.reply n)) ∧
      Called E.code.opening n t b (List.ofFn s) [] (P.openBit n b s t) (K.opening n) ∧
      Called E.code.verify n t b [] (P.openBit n b s t)
        [P.verify n t b (P.openBit n b s t)] (K.verify n) := by
  dsimp only
  have T := E.scale.history n b s r
  refine ⟨?_,H.opening _ _ _ _ T,H.verify _ _ _ _ T
    (HonestImplementationRuntime.opening E.scale E.code _ _ b s T).2⟩
  intro i
  have A := E.scale.prefixLength n b s r i
  exact ⟨H.send _ _ _ _ A,H.reply _ _ _ _ A (HonestImplementationRuntime.send E.scale E.code _ _ b s A).2⟩

/-- On every live prefix within the round limit, the reply program meets its clock when the
public rule admits the sender's message. -/
theorem live {K : LocalCosts P} (H : Charged E K) {R : PublicStop.Rule} (L : LiveScale R E.scale)
    (n : ℕ) (t : Transcript) (r : Bits (P.receiverCoins n)) (m : Word)
    (valid : R.valid n t = true) (len : t.length ≤ P.rounds n)
    (ok : R.senderOK n t m = true) :
    Called E.code.reply n t false (List.ofFn r) m (P.reply n r t m) (K.reply n) := by
  have B := L n t valid len
  exact H.reply n t r m B.1 ((B.2.1 m ok).trans (Nat.le_add_left _ _))

end OwfCommit.HonestImplementationTiming
