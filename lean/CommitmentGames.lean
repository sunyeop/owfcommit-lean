import PostQuantumOWF
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace OwfCommit

open scoped ENNReal ComplexOrder

abbrev Message := List Bool
abbrev Transcript := List (Message × Message)

/-- Publicly verified, classical bit commitment. Each round adds a sender
    message and a receiver reply; empty messages allow either party to speak first.
    The two random tapes are independent. All bounds may depend on the public length. -/
structure BitProtocol where
  rounds : ℕ → ℕ
  senderCoins : ℕ → ℕ
  receiverCoins : ℕ → ℕ
  send : (n : ℕ) → Bool → Bits (senderCoins n) → Transcript → Message
  reply : (n : ℕ) → Bits (receiverCoins n) → Transcript → Message → Message
  openBit : (n : ℕ) → Bool → Bits (senderCoins n) → Transcript → Message
  verify : ℕ → Transcript → Bool → Message → Bool

def BitProtocol.honestTranscript (P : BitProtocol) (n : ℕ) (b : Bool)
    (s : Bits (P.senderCoins n)) (r : Bits (P.receiverCoins n)) : Transcript :=
  Nat.iterate (fun t =>
    let m := P.send n b s t
    t ++ [(m, P.reply n r t m)]) (P.rounds n) []

def PerfectlyCorrect (P : BitProtocol) : Prop :=
  ∀ n b s r, let t := P.honestTranscript n b s r
             P.verify n t b (P.openBit n b s t) = true

abbrev Operator (dim : ℕ) := Matrix (Fin dim) (Fin dim) ℂ

/-- The two states after the commit phase include the receiver, its transcript and abort flag,
    and an untouched reference. Both runs use the same initial receiver state. -/
structure ReceiverViews where
  dim : ℕ
  state : Bool → Operator dim
  positive : ∀ b, (state b).PosSemidef
  normalized : ∀ b, (state b).trace = 1

/-- For a Hermitian difference, the trace norm is the sum of absolute eigenvalues. -/
noncomputable def ReceiverViews.traceDistance (v : ReceiverViews) : ℝ≥0∞ :=
  let h := (v.positive false).isHermitian.sub (v.positive true).isHermitian
  ENNReal.ofReal ((∑ i, |h.eigenvalues i|) / 2)

/-- Basis labels of the registers in Definition 3.3. Equal labels may index
    different private basis states. The state can be subnormalized after aborts. -/
structure OpeningTest where
  dim : ℕ
  transcript : Fin dim → Transcript
  bit : Fin dim → Bool
  witness : Fin dim → Message
  state : Operator dim
  effect : Operator dim
  state_pos : state.PosSemidef
  trace_le_one : state.trace.re ≤ 1
  effect_pos : effect.PosSemidef
  effect_le_one : (1 - effect).PosSemidef
  classical_state : ∀ i j, transcript i ≠ transcript j → state i j = 0
  classical_effect : ∀ i j, transcript i ≠ transcript j → effect i j = 0

/-- The acceptance projector acts on both sides of the state. Measuring the
    bit removes only cross-bit entries; the witness and private memory remain coherent. -/
def OpeningTest.challengeState (test : OpeningTest) (P : BitProtocol) (n : ℕ)
    (measureBit : Bool) : Operator test.dim :=
  fun i j =>
    if P.verify n (test.transcript i) (test.bit i) (test.witness i) &&
       P.verify n (test.transcript j) (test.bit j) (test.witness j) &&
       (!measureBit || (test.bit i == test.bit j))
    then test.state i j else 0

noncomputable def OpeningTest.signedGap (test : OpeningTest) (P : BitProtocol) (n : ℕ) : ℝ :=
  (test.effect * test.challengeState P n false).trace.re -
    (test.effect * test.challengeState P n true).trace.re

/-- Semantics to be supplied by the computational model. The receiver ranges
    over arbitrary strategies and initial states at each length. A sender and
    distinguisher form a single uniform adversary across all lengths. The
    methods must interpret the supplied protocol's circuits and real transcript. -/
structure ExecutionModel where
  uniformClassicalP : BitProtocol → Prop
  Receiver : ℕ → Type
  views : (P : BitProtocol) → (n : ℕ) → Receiver n → ReceiverViews
  Attack : Type
  openingTest : BitProtocol → Attack → ℕ → OpeningTest

def StatisticallyHiding (E : ExecutionModel) (P : BitProtocol) : Prop :=
  ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧ ∀ n R, (E.views P n R).traceDistance ≤ ε n

def CollapseBinding (E : ExecutionModel) (P : BitProtocol) : Prop :=
  ∀ A : E.Attack,
    Negligible (fun n => ENNReal.ofReal |(E.openingTest P A n).signedGap P n|)

end OwfCommit
