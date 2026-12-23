import V19UniformInverter
import Mathlib.Analysis.Real.Cardinality

/-! The fixed finite gate interpreter cannot exactly realize every finite
instrument, even when the input state has dimension one. -/
namespace OwfCommit.V19CandidateDilationObstruction

open Matrix ClassicalInteraction ProverInstruments SourceStopExecution V19UniformInverter
open scoped ENNReal
noncomputable section

def successProbability (mode : Mode) (readout : Readout) (n : ℕ) (block : V19GateStream.Block) : ℝ :=
  (((runBlock mode readout n block).map Option.isSome) true).toReal

/-- Allow all register widths, all circuit lengths and every supported
readout. Each block still has a finite serialized description. -/
def observed : Set ℝ :=
  {p | ∃ mode readout n block, successProbability mode readout n block = p}

private abbrev Description := ℕ × ℕ × ℕ × Bool × List Bool

private def observedOf : Description → ℝ
  | (n, flag, first, rewind, bits) =>
    (V19GateStream.decode bits).elim 0
      (successProbability (if rewind then .rewind else .chronological) ⟨flag,first⟩ n)

theorem observed_countable : observed.Countable := by
  apply (Set.countable_range observedOf).mono
  rintro p ⟨mode, readout, n, block, rfl⟩
  obtain ⟨flag,first⟩ := readout
  cases mode
  · refine ⟨(n,flag,first,false,V19GateStream.encode block), ?_⟩
    simp [observedOf]
  · refine ⟨(n,flag,first,true,V19GateStream.encode block), ?_⟩
    simp [observedOf]

theorem exists_forbidden_probability : ∃ p ∈ Set.Ioo (0 : ℝ) 1, p ∉ observed := by
  by_contra! contain
  exact (not_le_of_gt (show (0 : ℝ) < 1 by norm_num))
    (Cardinal.Real.Ioo_countable_iff.mp (observed_countable.mono contain))

private def amplitude (r : ℝ) : Operator 1 :=
  (Real.sqrt r : ℂ) • (1 : Operator 1)

private theorem amplitude_adjoint (r : ℝ) : (amplitude r)ᴴ = amplitude r := by
  unfold amplitude
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

private theorem amplitude_square (r : ℝ) (h : 0 ≤ r) :
    amplitude r * amplitude r = (r : ℂ) • (1 : Operator 1) := by
  unfold amplitude
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt h]

/-- A coin whose two branches both preserve the private state. -/
def bernoulli (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1) : Instrument Bool 1 where
  rank _ := 1
  kraus b _ := amplitude (if b then p else 1-p)
  complete := by
    simp only [Fintype.sum_bool,Fintype.sum_unique,Bool.false_eq_true,ite_false,ite_true,
      amplitude_adjoint,amplitude_square (1-p) (sub_nonneg.mpr leOne),amplitude_square p nonneg]
    rw [← add_smul, ← Complex.ofReal_add, add_comm p, sub_add_cancel, Complex.ofReal_one, one_smul]

theorem bernoulli_true (p : ℝ) (nonneg : 0 ≤ p) (leOne : p ≤ 1) (ρ : State 1) :
    (Quantum.law (bernoulli p nonneg leOne) ρ true).toReal = p := by
  rw [Quantum.law_apply]
  change (ENNReal.ofReal (∑ _ : Fin 1, amplitude p * ρ.density * (amplitude p)ᴴ).trace.re).toReal = p
  simp only [Fintype.sum_unique, amplitude_adjoint]
  rw [Matrix.trace_mul_cycle, amplitude_square p nonneg,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, ρ.normalized, smul_eq_mul, mul_one,
    Complex.ofReal_re, ENNReal.toReal_ofReal nonneg]

/-- A rank-one-per-branch instrument whose Boolean law cannot equal any
success-bit law of the fixed finite gate interpreter. -/
theorem exists_instrument_without_exact_readout :
    ∃ I : Instrument Bool 1, (∀ b, I.rank b = 1) ∧
      ∀ (ρ : State 1) (mode : Mode) (readout : Readout) (n : ℕ) (block : V19GateStream.Block),
        Quantum.law I ρ ≠ (runBlock mode readout n block).map Option.isSome := by
  obtain ⟨p,bounds,excluded⟩ := exists_forbidden_probability
  refine ⟨bernoulli p bounds.1.le bounds.2.le, fun _ => rfl, ?_⟩
  intro ρ mode readout n block equal
  apply excluded
  refine ⟨mode, readout, n, block, ?_⟩
  rw [successProbability, ← equal, bernoulli_true]

/-- The same obstruction holds for the interpreter's entire word machine,
including executions that abort before reading a block. -/
theorem exists_instrument_without_exact_machine :
    ∃ I : Instrument Bool 1, (∀ b, I.rank b = 1) ∧
      ∀ (ρ : State 1) (d : ℕ → ℕ) (Q : QuantumCode d) (n : ℕ) (input : Bits (d n)),
        Quantum.law I ρ ≠ (Q.execute n input).map Option.isSome := by
  obtain ⟨I, ranks, excluded⟩ := exists_instrument_without_exact_readout
  refine ⟨I, ranks, ?_⟩
  intro ρ d Q n input
  cases parsed : Q.parsed n input with
  | none =>
    rw [Q.execute_invalid _ _ parsed]
    have h := excluded ρ .chronological ⟨0,0⟩ 0 ⟨0,[],[],[]⟩
    simpa [runBlock, Readout.Fits, PMF.pure_map] using h
  | some block =>
    rw [QuantumCode.execute, parsed]
    exact excluded ρ Q.mode Q.layout n block

end
end OwfCommit.V19CandidateDilationObstruction
