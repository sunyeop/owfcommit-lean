import OwfCommit.Model.PostQuantumOWF
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Bit commitment with classical messages and quantum memory

The hiding experiment compares the receiver's final states for two committed bits. The
binding experiment verifies an opening and tests the effect of measuring its bit. The
same protocol determines the public transcript and verification rule in both
experiments.
-/

namespace OwfCommit

open scoped ENNReal ComplexOrder

/-- A classical message of variable length. -/
abbrev Message := List Bool
/-- Sender messages paired with receiver replies in chronological order. -/
abbrev Transcript := List (Message × Message)

/-- A publicly verifiable bit commitment with independent random tapes for the honest
parties. Each round records a sender message followed by a reply. Empty messages allow
either party to speak first. -/
structure BitProtocol where
  rounds : ℕ → ℕ
  senderCoins : ℕ → ℕ
  receiverCoins : ℕ → ℕ
  send : (n : ℕ) → Bool → Bits (senderCoins n) → Transcript → Message
  reply : (n : ℕ) → Bits (receiverCoins n) → Transcript → Message → Message
  openBit : (n : ℕ) → Bool → Bits (senderCoins n) → Transcript → Message
  verify : ℕ → Transcript → Bool → Message → Bool

/-- Starting with the empty history, append the honest exchange in each round using the same
pair of random tapes throughout. -/
def BitProtocol.honestTranscript (P : BitProtocol) (n : ℕ) (b : Bool)
    (s : Bits (P.senderCoins n)) (r : Bits (P.receiverCoins n)) : Transcript :=
  Nat.iterate (fun t =>
    let m := P.send n b s t
    t ++ [(m, P.reply n r t m)]) (P.rounds n) []

/-- The honest opening is accepted for every bit and every pair of honest tapes, including
at the smallest parameter values. -/
def PerfectlyCorrect (P : BitProtocol) : Prop :=
  ∀ n b s r, let t := P.honestTranscript n b s r
             P.verify n t b (P.openBit n b s t) = true

abbrev Operator (dim : ℕ) := Matrix (Fin dim) (Fin dim) ℂ

/-- A pair of density matrices on the same space. In the commitment game each state includes
the receiver's memory, transcript, abort flag and untouched reference. Both experiments
start from the same joint input state. -/
structure ReceiverViews where
  dim : ℕ
  state : Bool → Operator dim
  positive : ∀ b, (state b).PosSemidef
  normalized : ∀ b, (state b).trace = 1

/-- Half the trace norm of the difference, computed from the eigenvalues of that Hermitian
matrix. -/
noncomputable def ReceiverViews.traceDistance (v : ReceiverViews) : ℝ≥0∞ :=
  let h := (v.positive false).isHermitian.sub (v.positive true).isHermitian
  ENNReal.ofReal ((∑ i, |h.eigenvalues i|) / 2)

/-- In Definition 3.3 the public transcript labels the blocks of the opening state and the
final effect. Distinct basis vectors can have the same public labels and differ in
private memory. Abort branches may reduce the trace below one. -/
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

/-- Restrict both matrix indices to valid openings. When `measureBit` is true, retain only
the entries with equal bits. Distinct opening witnesses for the same bit can remain
coherent. -/
def OpeningTest.challengeState (test : OpeningTest) (P : BitProtocol) (n : ℕ)
    (measureBit : Bool) : Operator test.dim :=
  fun i j =>
    if P.verify n (test.transcript i) (test.bit i) (test.witness i) &&
       P.verify n (test.transcript j) (test.bit j) (test.witness j) &&
       (!measureBit || (test.bit i == test.bit j))
    then test.state i j else 0

/-- Acceptance probability without the bit measurement minus acceptance probability with it.
Rejected openings contribute zero in both terms. -/
noncomputable def OpeningTest.signedGap (test : OpeningTest) (P : BitProtocol) (n : ℕ) : ℝ :=
  (test.effect * test.challengeState P n false).trace.re -
    (test.effect * test.challengeState P n true).trace.re

/-- Choose a receiver separately at each security parameter. A sender and its distinguisher
constitute a uniform strategy that acts at every length. The model also specifies the
computational cost criterion for honest execution. -/
structure ExecutionModel where
  uniformClassicalP : BitProtocol → Prop
  Receiver : ℕ → Type
  views : (P : BitProtocol) → (n : ℕ) → Receiver n → ReceiverViews
  Attack : Type
  openingTest : BitProtocol → Attack → ℕ → OpeningTest

/-- The same negligible bound applies at each length to every allowed receiver and initial
state. -/
def StatisticallyHiding (E : ExecutionModel) (P : BitProtocol) : Prop :=
  ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧ ∀ n R, (E.views P n R).traceDistance ≤ ε n

/-- For each uniform sender and distinguisher, the absolute change in acceptance probability
caused by measuring the verified bit is negligible. -/
def CollapseBinding (E : ExecutionModel) (P : BitProtocol) : Prop :=
  ∀ A : E.Attack,
    Negligible (fun n => ENNReal.ofReal |(E.openingTest P A n).signedGap P n|)

end OwfCommit
