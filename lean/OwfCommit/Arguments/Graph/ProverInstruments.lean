import OwfCommit.Arguments.Graph.GraphInteraction

/-!
# Measured actions of the graph prover

Each measurement outcome determines a report and a conditional quantum state. Weighting the
state by its probability recovers the branch operator, even at probability zero. The initial
prover memory may be correlated with the generated statement.
-/
namespace OwfCommit.ProverInstruments

open Matrix GraphInteraction ClassicalInteraction RelationExecution ArgumentReduction HamiltonianProtocol
open scoped ComplexOrder ENNReal
noncomputable section

structure State (d : ℕ) where
  density : Operator d
  positive : density.PosSemidef
  normalized : density.trace = 1

structure Action (C : Type) (d : ℕ) where
  outcomes : ℕ
  instrument : Instrument (Fin outcomes) d
  report : Fin outcomes → Option (Message × C)

namespace Action

variable {C d} (U : Action C d) (ρ : State d)

def branch (i : Fin U.outcomes) : Operator d :=
  ∑ j, let K := U.instrument.kraus i j
       K * ρ.density * Kᴴ

theorem branch_pos (i : Fin U.outcomes) : (U.branch ρ i).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ => ρ.positive.mul_mul_conjTranspose_same (U.instrument.kraus i j)

theorem total : ∑ i, (U.branch ρ i).trace = 1 := by
  simp only [branch, Matrix.trace_sum]
  calc
    _ = ∑ i, ∑ j, ((U.instrument.kraus i j)ᴴ * U.instrument.kraus i j * ρ.density).trace := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ => Matrix.trace_mul_cycle _ _ _
    _ = _ := by simp_rw [← Matrix.trace_sum, ← Finset.sum_mul]; rw [U.instrument.complete,one_mul,ρ.normalized]

def weight (i : Fin U.outcomes) : ℝ := (U.branch ρ i).trace.re

theorem weight_nonneg (i : Fin U.outcomes) : 0 ≤ U.weight ρ i :=
  (Complex.nonneg_iff.mp (U.branch_pos ρ i).trace_nonneg).1

def outcomeLaw : PMF (Fin U.outcomes) := PMF.ofFintype (fun i => ENNReal.ofReal (U.weight ρ i)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => U.weight_nonneg ρ i)]
  have h := congrArg Complex.re (U.total ρ)
  simp only [Complex.re_sum, Complex.one_re] at h
  simp [weight,h])

theorem trace_real (i : Fin U.outcomes) : (U.branch ρ i).trace = (U.weight ρ i : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using (Complex.nonneg_iff.mp (U.branch_pos ρ i).trace_nonneg).2.symm

def posterior (i : Fin U.outcomes) : State d where
  density := if U.weight ρ i = 0 then ρ.density else (U.weight ρ i)⁻¹ • U.branch ρ i
  positive := by
    split
    · exact ρ.positive
    · exact (U.branch_pos ρ i).smul (inv_nonneg.mpr (U.weight_nonneg ρ i))
  normalized := by
    split
    · exact ρ.normalized
    · rename_i h
      rw [Matrix.trace_smul, Complex.real_smul, U.trace_real, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h, Complex.ofReal_one]

/-- This identity also holds on zero-probability outcomes. -/
theorem weighted_posterior (i : Fin U.outcomes) :
    (U.outcomeLaw ρ i).toReal • (U.posterior ρ i).density = U.branch ρ i := by
  change (ENNReal.ofReal (U.weight ρ i)).toReal • _ = _
  rw [ENNReal.toReal_ofReal (U.weight_nonneg ρ i)]
  by_cases hz : U.weight ρ i = 0
  · have h := (U.branch_pos ρ i).trace_eq_zero_iff.mp (by rw [U.trace_real, hz, Complex.ofReal_zero])
    rw [hz,zero_smul,h]
  · simp only [posterior,hz,ite_false,← mul_smul,mul_inv_cancel₀ hz,one_smul]

def run : PMF (Option (Message × (C × State d))) :=
  (U.outcomeLaw ρ).map fun i => (U.report i).map fun (m,c) => (m,c,U.posterior ρ i)

end Action

/-- The circuits may inspect the public interaction and the prover's
    classical control. Their Kraus matrices are independent of the
    description of the private density matrix and the future challenge. -/
structure Circuits (C : Type) (h d : ℕ) where
  send : ℕ → Edge h → Commitments h → Transcript → C → Action C d
  answer : ℕ → Commitments h → Bool → C → Action C d

def Circuits.toProver {C h d} (U : Circuits C h d) : Prover (C × State d) h where
  send j e t u s := (U.send j e t u s.1).run s.2
  answer j t b s := (U.answer j t b s.1).run s.2

structure Family (R : Relation) where
  Program : Type
  Control : Program → ℕ → Type
  generate : Program → ℕ → PMF (FalseSample R)
  start : (a : Program) → (n : ℕ) → Message → GraphInstance → Control a n
  circuits : (a : Program) → BitProtocol → (n : ℕ) → Message → (G : GraphInstance) →
    (d : ℕ) → Circuits (Control a n) G.vertices d

private def pack {C : Type} {d : ℕ} : Option (Message × (C × State d)) →
    Option (Message × ((dim : ℕ) × (C × State dim))) :=
  Option.map (fun (m,s) => (m,⟨d,s⟩))

/-- The conditional prover memory supplied by the generator is used
    directly. Padding with any additional initialized work qubits is the
    generator's responsibility. -/
def Family.machines {R : Relation} (U : Family R) : Machines R where
  Program := U.Program
  Memory a n := (d : ℕ) × (U.Control a n × State d)
  generate := U.generate
  initialMemory a n x g w := PMF.pure ⟨w.dim,U.start a n x g,⟨w.density,w.positive,w.normalized⟩⟩
  prover a P n x g := {
    send := fun j e earlier t s =>
      (((U.circuits a P n x g s.1).toProver).send j e earlier t s.2).map pack
    answer := fun j t b s => (((U.circuits a P n x g s.1).toProver).answer j t b s.2).map pack }

end
end OwfCommit.ProverInstruments
