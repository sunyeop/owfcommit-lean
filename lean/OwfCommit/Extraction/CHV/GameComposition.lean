import OwfCommit.Extraction.CHV.HistoryTrace
import OwfCommit.Extraction.CHV.FullSpaceNode

/-! Compose branch equalities and the terminal read into equality of
acceptance probabilities on a finite adaptive experiment. Each branch
can remove different completed workspace, including on abort. The trace
calculation uses unnormalized operators, also on zero-probability paths. -/
namespace OwfCommit.CHVGameComposition
open ClassicalInteraction Matrix
open scoped Classical Kronecker
noncomputable section

variable {O : Type} [Fintype O] {d g r : ℕ}

inductive Tree (O : Type) [Fintype O] (dim : ℕ) where
  | output (read : Instrument Bool dim)
  | step (call : Instrument O dim) (next : O → Tree O dim)

def Tree.instrument : Tree O d → Instrument Bool d
  | .output read => read
  | .step call next => InstrumentComposition.thenBranch call (fun o => (next o).instrument)

abbrev Marginal (g d r : ℕ) := JointOperator g r → JointOperator d r

/-- Local Kraus comparisons use the reached output's own marginal.
A terminal observable needs agreement only on the two reported events. -/
inductive Matches (r : ℕ) : Tree O g → Tree O d → Marginal g d r → Prop where
  | output {G : Instrument Bool g} {L : Instrument Bool d} {cut : Marginal g d r}
      (read : ∀ b ρ, (G.branch b ρ).trace = (L.branch b (cut ρ)).trace) :
      Matches r (.output G) (.output L) cut
  | step {G : Instrument O g} {L : Instrument O d} {cut : Marginal g d r}
      {left : O → Tree O g} {right : O → Tree O d} (after : O → Marginal g d r)
      (row : ∀ o ρ, after o (G.branch o ρ) = L.branch o (cut ρ))
      (next : ∀ o, Matches r (left o) (right o) (after o)) :
      Matches r (.step G left) (.step L right) cut

theorem Matches.terminal {left : Tree O g} {right : Tree O d} {cut : Marginal g d r}
    (eq : Matches r left right cut) (b : Bool) (ρ : JointOperator g r) :
    (left.instrument.branch b ρ).trace = (right.instrument.branch b (cut ρ)).trace := by
  induction eq generalizing ρ with
  | output read => exact read b ρ
  | step after row next ih =>
    simp only [Tree.instrument,InstrumentComposition.thenBranch_branch,Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro o _
    exact (ih o _).trans (by rw [row])

/-- Assemble the terminal comparison from an actual channel equality
and trace preservation of discarding its final scratch. -/
theorem output_of_branch {G : Instrument Bool g} {L : Instrument Bool d} {cut : Marginal g d r}
    (after : Bool → Marginal g d r) (trace : ∀ b ρ, (after b ρ).trace = ρ.trace)
    (branch : ∀ b ρ, after b (G.branch b ρ) = L.branch b (cut ρ)) :
    Matches (O := O) r (.output G) (.output L) cut := by
  apply Matches.output
  intro b ρ
  exact (trace b _).symm.trans (congrArg Matrix.trace (branch b ρ))

private theorem one_reference (I : Instrument Bool d) (b : Bool) (ρ : ProverInstruments.State d) :
    (I.branch b (ρ.density ⊗ₖ (1 : Operator 1))).trace =
      (∑ j, I.kraus b j * ρ.density * (I.kraus b j)ᴴ).trace := by
  rw [Instrument.branch,Matrix.trace_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  let K := I.kraus b j
  change (((K ⊗ₖ (1 : Operator 1)) * (ρ.density ⊗ₖ (1 : Operator 1))) *
    (K ⊗ₖ (1 : Operator 1))ᴴ).trace = _
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,Matrix.trace_kronecker]
  simp [K]

/-- The unnormalized comparisons give equality of the entire two-outcome
PMF, including the probability of rejection. -/
theorem Matches.law {left : Tree O g} {right : Tree O d} {cut : Marginal g d 1}
    (eq : Matches 1 left right cut) (σ : ProverInstruments.State g) (ρ : ProverInstruments.State d)
    (start : cut (σ.density ⊗ₖ (1 : Operator 1)) = ρ.density ⊗ₖ (1 : Operator 1)) :
    SourceStopExecution.Quantum.law left.instrument σ = SourceStopExecution.Quantum.law right.instrument ρ := by
  ext b
  rw [SourceStopExecution.Quantum.law_apply,SourceStopExecution.Quantum.law_apply,
    ← one_reference,← one_reference,eq.terminal,start]

end
end OwfCommit.CHVGameComposition
