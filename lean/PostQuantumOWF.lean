import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
import Mathlib.Probability.Distributions.Uniform

/-!
# Post-quantum one-way functions

Definition 3.1 of the manuscript, parameterized by a computational model.
For the circuit formulation see Buxbaum and Mahmoody, Definitions 2 and 10
(https://doi.org/10.62056/a6ksr-10k).
-/

namespace OwfCommit

open scoped ENNReal

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev FunctionFamily (d : ℕ → ℕ) := (n : ℕ) → Bits n → Bits (d n)

/-- Classical output distribution of an inverter given the public length and image.
    Failure to produce an n-bit candidate, including abort, is represented by `none`. -/
abbrev InverterLaw (d : ℕ → ℕ) := (n : ℕ) → Bits (d n) → PMF (Option (Bits n))

/-- Sample the input uniformly, run the inverter on its image, and accept any preimage. -/
noncomputable def inversionProbability {d : ℕ → ℕ} (f : FunctionFamily d)
    (run : InverterLaw d) (n : ℕ) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (Bits n)).bind fun x =>
    (run n (f n x)).map fun
      | none => false
      | some x' => decide (f n x' = f n x)) true

/-- An interface for the machine model underlying the assumption. An instantiation
    must range over all admissible programs. A single program acts at every input
    length, gets n in unary, and has a worst-case polynomial time bound. The quantum
    run starts with fresh workspace, with no advice, and returns its measured output. -/
structure ComputationModel (d : ℕ → ℕ) where
  ClassicalP : Type
  eval : ClassicalP → FunctionFamily d
  UniformQPT : Type
  run : UniformQPT → InverterLaw d

/-- The asymptotic predicate used by VCVio's `negligible`. -/
abbrev Negligible (p : ℕ → ℝ≥0∞) : Prop :=
  Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ≥0∞)) p

/-- Output length is polynomially bounded, a single classical program evaluates
    the family, and each uniform quantum inverter has negligible success. -/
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
