import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
import Mathlib.Probability.Distributions.Uniform

/-!
# One-wayness against uniform quantum computation

In Definition 3.1 the security parameter determines the input length. An inverter sees
that length and the image of a uniformly sampled input. Its success event is equality of
images, so any preimage counts.

The computation model fixes the classical evaluators and the quantum inverters before
the function family is chosen. For a circuit formulation see Buxbaum and Mahmoody,
Definitions 2 and 10 (https://doi.org/10.62056/a6ksr-10k).
-/

namespace OwfCommit

open scoped ENNReal

/-- Bit strings of a fixed length, indexed from zero. -/
abbrev Bits (n : ℕ) := Fin n → Bool
/-- At length `n`, the function takes `n` input bits and returns `d n` output bits. -/
abbrev FunctionFamily (d : ℕ → ℕ) := (n : ℕ) → Bits n → Bits (d n)

/-- Classical output distribution conditional on the public length and the image. The
outcome `none` includes aborts and outputs of the wrong length. -/
abbrev InverterLaw (d : ℕ → ℕ) := (n : ℕ) → Bits (d n) → PMF (Option (Bits n))

/-- Average the probability of finding a preimage over a fresh uniform input and the
inverter's randomness and measurements. -/
noncomputable def inversionProbability {d : ℕ → ℕ} (f : FunctionFamily d)
    (run : InverterLaw d) (n : ℕ) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (Bits n)).bind fun x =>
    (run n (f n x)).map fun
      | none => false
      | some x' => decide (f n x' = f n x)) true

/-- The evaluator and inverter interfaces at a fixed output width function. An instance
determines the admissible programs and their interpretation. In the uniform model each
program has a worst-case polynomial clock, receives the length in unary and works at all
lengths without advice. -/
structure ComputationModel (d : ℕ → ℕ) where
  ClassicalP : Type
  eval : ClassicalP → FunctionFamily d
  UniformQPT : Type
  run : UniformQPT → InverterLaw d

/-- A nonnegative function is negligible if it decays faster than every inverse power of the
security parameter. This is the asymptotic predicate used by VCVio's `negligible`. -/
abbrev Negligible (p : ℕ → ℝ≥0∞) : Prop :=
  Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ≥0∞)) p

/-- A classical program evaluates the family at all lengths and the output width is
polynomially bounded. Each admissible quantum inverter has its own negligible upper
bound on success. -/
structure IsPostQuantumOWF {d : ℕ → ℕ} (M : ComputationModel d)
    (f : FunctionFamily d) : Prop where
  outputLength : ∃ C k : ℕ, ∀ n, d n ≤ C * (n + 1) ^ k
  computable : ∃ program : M.ClassicalP, M.eval program = f
  oneWay : ∀ A : M.UniformQPT, Negligible (inversionProbability f (M.run A))

/-- For a constant function, returning any fixed candidate succeeds on every input. -/
theorem inversionProbability_const {d : ℕ → ℕ} (image : ∀ n, Bits (d n))
    (candidate : ∀ n, Bits n) (n : ℕ) :
    inversionProbability (fun n _ => image n)
      (fun n _ => PMF.pure (some (candidate n))) n = 1 := by
  simp [inversionProbability]

end OwfCommit
