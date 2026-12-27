import OwfCommit.Circuits.Printing.Flat
import OwfCommit.Circuits.Printing.Round

/-!
# Discarding the trailing register of a printed circuit

The last `l` wires start at zero. Summing over their final basis states
gives a channel on the first `p` wires, including when these wires are
entangled with an untouched reference.
-/
namespace OwfCommit.PrintedCircuit

open ClassicalInteraction Matrix
open Cslib.Quantum (Circuit)
open CHVStartupWirePadding (pairBasis)
open FrontierCircuit (operator interpret operator_eq)

noncomputable section

def sliceK (p l : ℕ) (C : Circuit (p+l)) (b : Fin (2^l)) : Operator (2^p) :=
  fun i j => operator C (pairBasis p l (i,b)) (pairBasis p l (j,0))

theorem sliceK_complete (p l : ℕ) (C : Circuit (p+l)) :
    ∑ b : Fin (2^l), (sliceK p l C b)ᴴ * sliceK p l C b = 1 := by
  ext i j : 1
  have h := congrArg (fun M : Operator (2^(p+l)) =>
    M (pairBasis p l (i,0)) (pairBasis p l (j,0))) (FrontierCircuit.Simulation.gram C)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  rw [← (pairBasis p l).sum_comp, Fintype.sum_prod_type, Finset.sum_comm] at h
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sliceK,
    Matrix.one_apply, (pairBasis p l).injective.eq_iff, Prod.mk.injEq, and_true] using h

def channel (p l : ℕ) (C : Circuit (p+l)) : Instrument Unit (2^p) where
  rank _ := 2^l
  kraus _ := sliceK p l C
  complete := by
    rw [Fintype.sum_unique]
    exact sliceK_complete p l C

theorem sliceK_eq {p : ℕ} (U : Flat p) (b : Fin (2^U.extra)) :
    sliceK p U.extra (interpret U.word) b = U.K b := by
  unfold sliceK
  rw [operator_eq]
  rfl

theorem channel_apply {p r : ℕ} (U : Flat p) (ρ : JointOperator (2^p) r) :
    (channel p U.extra (interpret U.word)).branch () ρ =
      ∑ b, CircuitSimulatorSource.act (U.K b) ρ := by
  change (∑ b : Fin (2^U.extra),
    CircuitSimulatorSource.act (sliceK p U.extra (interpret U.word) b) ρ) = _
  simp only [sliceK_eq]

end

end OwfCommit.PrintedCircuit
