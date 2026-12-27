import OwfCommit.Strings.Decay
import OwfCommit.Opening.TerminalCircuit.Output
import OwfCommit.Simulation.QueryCompiler.Binary
import OwfCommit.Model.SemanticUniformity

/-!
# Generating the public length from the security parameter

The register routine takes a delimited unary input. Equivalent criteria
use a clocked machine on the plain word `1^n` that outputs `1^(m n)`, any
word of length `m n`, or a binary encoding of a polynomially bounded value
`m n`. Diagonal examples separate these criteria from a polynomial bound
alone, independently of the cryptographic assumptions.
-/
namespace OwfCommit.LengthBridge

open Filter
open UniformWordMachine (Machine)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open StringCommitment (Generated indexWidth)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open PermutationIndexDivide (value)

variable {m : ℕ → ℕ}

private theorem room : Fits id ones := WordAlgorithmJoin.fit.mpr (self id)

/-- Equivalently, one machine starts with `n` ones on its input stack,
halts within its polynomial clock and outputs exactly `m n` ones. -/
theorem generated_iff_outputs :
    Generated m ↔ ∃ M : Machine, ∀ n, Outputs M n (ones n) (ones (m n)) := by
  constructor
  · intro g
    have delimited := VerifierInputField.unary room (identity id ones) (n := id)
    have run := delimited.seq g
    exact WordAlgorithmRelease.machine run (fits_of_computes run room)
  · rintro ⟨M, run⟩
    exact TerminalCircuitOutput.clock.seq (WordAlgorithmInvoke.computes M room (self id) run)

/-- It suffices for one clocked machine to halt with any output of length
`m n`. Counting the output symbols recovers the unary length, including
when the word is empty. -/
theorem generated_iff_length :
    Generated m ↔ ∃ M : Machine, ∀ n, ∃ r,
      M.run n (ones n) = some r ∧ r.output.length = m n := by
  constructor
  · intro g
    obtain ⟨M, run⟩ := generated_iff_outputs.mp g
    refine ⟨M, fun n => ?_⟩
    obtain ⟨a, ok, out⟩ := run n
    exact ⟨a, ok, by rw [out, ones, List.length_replicate]⟩
  · rintro ⟨M, run⟩
    choose r ok size using run
    have call : Computes id ones (fun n => (r n).output) :=
      WordAlgorithmInvoke.computes M room (self id) (fun n => ⟨r n, ok n, rfl⟩)
    exact TerminalCircuitOutput.clock.seq
      (WordAlgorithmSum.numEq (HonestImplementationBits.len room call) size)

/-- A conventional binary length generator may use leading zeroes.
The value is read most significant bit first, with the empty word denoting zero. -/
def Binary (m : ℕ → ℕ) : Prop :=
  ∃ M : Machine, ∀ n, ∃ r,
    M.run n (ones n) = some r ∧ value r.output = m n

/-- Binary output and a polynomial bound on the public length are
exactly the original uniform generation requirement. -/
theorem generated_iff_binary : Generated m ↔ Poly id m ∧ Binary m := by
  constructor
  · intro g
    have run := VerifierQueryBinary.repr (ArgumentImplementationJobs.unary_room id) g
    have delimited := VerifierInputField.unary room (identity id ones) (n := id)
    have binary := delimited.seq run
    obtain ⟨M, ok⟩ := WordAlgorithmRelease.machine binary (fits_of_computes binary room)
    refine ⟨StringCommitment.length_poly g, M, fun n => ?_⟩
    obtain ⟨a, done, out⟩ := ok n
    exact ⟨a, done, by rw [out, RoundInputCodeBinary.exact_value]⟩
  · rintro ⟨bound, M, run⟩
    choose r ok out using run
    have call : Computes id ones (fun n => (r n).output) :=
      WordAlgorithmInvoke.computes M room (self id) (fun n => ⟨r n, ok n, rfl⟩)
    have small : Poly id (fun n => value (r n).output) := bound.mono fun n => (out n).le
    exact TerminalCircuitOutput.clock.seq
      (WordAlgorithmSum.numEq (RoundInputCodeBinary.decode room call small) out)

/-- In the binary criterion the bound on the *value* is indispensable.
Writing a one followed by n zeroes only takes polynomial time. -/
theorem binary_exponential :
    Binary (fun n => 2^n) ∧ ¬Generated (fun n => 2^n) := by
  constructor
  · have write : Computes id ones PermutationIndexWidth.power :=
      GateArithmeticPacket.cat room (WordAlgorithmRelease.literal room [true])
        (WordAlgorithmBit.uniformBits (n := id) room (identity id ones) false)
    obtain ⟨M, ok⟩ := WordAlgorithmRelease.machine write (fits_of_computes write room)
    refine ⟨M, fun n => ?_⟩
    obtain ⟨a, done, out⟩ := ok n
    exact ⟨a, done, by rw [out, PermutationIndexWidth.value_power]⟩
  · intro g
    obtain ⟨c, k, bound⟩ := StringCommitment.length_poly g
    have lim := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).const_mul
      (2 * (c : ℝ))
    rw [mul_zero] at lim
    obtain ⟨n, pos, small⟩ :=
      ((eventually_gt_atTop (0 : ℕ)).and (lim.eventually (gt_mem_nhds zero_lt_one))).exists
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, pow_succ] at small
    have large : (2 : ℝ)^j ≤ (c : ℝ) * ((j+1 : ℕ) : ℝ)^k := by exact_mod_cast bound j
    linarith

/-- A polynomial envelope alone cannot supply the generator. In fact,
even a choice of two distinct lengths at each n can defeat every
generator at arbitrarily large parameters. -/
theorem diagonal (a b : ℕ → ℕ) (different : ∀ n, a n ≠ b n) :
    ∃ m : ℕ → ℕ, (∀ n, m n = a n ∨ m n = b n) ∧
      ∀ g, Generated g → ∃ᶠ n in atTop, m n ≠ g n := by
  let _ := SemanticUniformity.machine_countable
  let _ : Nonempty Machine := ⟨UniformWordMachine.copyMachine⟩
  obtain ⟨enum, onto⟩ := exists_surjective_nat Machine
  let estimate := fun n => ((enum (Nat.unpair n).1).run n (ones n)).map (fun r => r.output.length)
  refine ⟨fun n => if estimate n = some (a n) then b n else a n, ?_, ?_⟩
  · intro n
    dsimp only
    split <;> simp
  intro g generated
  obtain ⟨M, run⟩ := generated_iff_length.mp generated
  obtain ⟨i, rfl⟩ := onto M
  apply frequently_atTop.mpr
  intro k
  let n := Nat.pair i k
  obtain ⟨r, ok, out⟩ := run n
  have predicted : estimate n = some (g n) := by
    unfold estimate
    rw [show (Nat.unpair n).1 = i by simp [n], ok, Option.map_some, out]
  refine ⟨n, Nat.right_le_pair i k, ?_⟩
  dsimp only
  rw [predicted]
  split
  · rename_i h
    rw [Option.some.inj h]
    exact (different n).symm
  · rename_i h
    exact fun e => h (congrArg some e.symm)

/-- Even a constant padded index width does not suffice to generate the
exact length. Each of the two lengths separately has that same width. -/
theorem bounded_counterexample :
    ∃ m : ℕ → ℕ, (∀ n, m n = 2 ∨ m n = 3) ∧ Poly id m ∧
      (∀ n, indexWidth (m n) = 2) ∧ ¬Generated m ∧
      ∀ g, Generated g → ∃ᶠ n in atTop, m n ≠ g n := by
  obtain ⟨m, choice, miss⟩ := diagonal (fun _ => 2) (fun _ => 3) (fun _ => by decide)
  refine ⟨m, choice, ⟨3, 0, ?_⟩, ?_, fun h => (miss m h).exists.elim (fun _ e => e rfl), miss⟩
  · intro n
    rcases choice n with h | h <;> simp [h]
  · intro n
    rcases choice n with h | h <;> rw [h] <;> decide

/-- The obstruction also occurs for strictly increasing lengths within
one bit of a fixed linear polynomial. It persists after finite changes. -/
theorem increasing_counterexample :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, 2*n+1 ≤ m n ∧ m n ≤ 2*n+2) ∧
      Poly id m ∧ ∀ g, Generated g → ∃ᶠ n in atTop, m n ≠ g n := by
  obtain ⟨m, choice, miss⟩ := diagonal (fun n => 2*n+1) (fun n => 2*n+2) (by intro n; omega)
  have bounds (n) : 2*n+1 ≤ m n ∧ m n ≤ 2*n+2 := by
    rcases choice n with h | h <;> omega
  refine ⟨m, ?_, bounds, ⟨2, 1, fun n => ?_⟩, miss⟩
  · intro i j less
    have := (bounds i).2
    have := (bounds j).1
    omega
  · simp only [id_eq, pow_one]
    have := (bounds n).2
    omega

end OwfCommit.LengthBridge
