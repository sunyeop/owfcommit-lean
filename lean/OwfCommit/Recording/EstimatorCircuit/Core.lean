import OwfCommit.Recording.GuessCircuit.Compile
import OwfCommit.Recording.TrialSubspace.Install
import OwfCommit.Opening.OpeningControlledGateHadamard

/-! Both projectors of the estimator use the same three-valued flag.
The preparation is the real orthogonal matrix obtained by rotating
the 0–2 plane and then the 0–1 plane with two Hadamards. -/
namespace OwfCommit.EstimatorCircuit
open Matrix FiniteGateSet GuessCircuitCompile
open HeavySourceEstimate.Layout (layout)
open NativeGuessRepair (Flagged)
open TrialSubspace (testA)
open InstrumentDilation (zeroEmbedding)
open private OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet
open private OwfCommit.NativeGuessRepair.flagVector
  OwfCommit.NativeGuessRepair.amplitude
  OwfCommit.NativeGuessRepair.flagProjector from OwfCommit.Binding.NativeGuessRepair
open scoped Classical Kronecker
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def turn : Operator 3 := !![1/2, invSqrtTwo, 1/2;
  1/2, -invSqrtTwo, 1/2;
  invSqrtTwo, 0, -invSqrtTwo]

theorem turn_unitary : turn * turnᴴ = 1 := by
  have fixed : (starRingEnd ℂ) invSqrtTwo = invSqrtTwo := Complex.conj_ofReal _
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [turn,Matrix.mul_apply,Fin.sum_univ_three,Matrix.conjTranspose_apply,
      show (starRingEnd ℂ) 2 = 2 by rw [← one_add_one_eq_two, map_add, map_one], fixed,OwfCommit.FiniteGateSet.scale_square] <;> ring

theorem turn_zero (j : Fin 3) :
    turn j 0 = OwfCommit.NativeGuessRepair.amplitude j := by
  fin_cases j <;> simp [turn,OwfCommit.NativeGuessRepair.amplitude,invSqrtTwo]

variable {d w : ℕ}

def gate (A : Operator 3) (B : Operator (d*w)) : Operator (d * (3*w)) :=
  (A ⊗ₖ B).submatrix (layout d w) (layout d w)

theorem gate_unit (A : Operator 3) (B : Operator (d*w))
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) :
    gate A B * (gate A B)ᴴ = 1 := by
  rw [gate, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

variable (D : Device d)

def blank : Fin (3*D.dilation.workspace) :=
  finProdFinEquiv ((0:Fin 3),D.dilation.blank)

def base := (D.word.circuit D.valid).dilation
def readout := (D.word.circuit D.valid).matchFlag

def flag (i : Fin (d * (3*D.dilation.workspace))) : Bool :=
  let j := layout d D.dilation.workspace i
  decide (j.1 = 0) || (decide (j.1 = 2) && readout D j.2)

def rotation : unitaryGroup (Fin (d * (3*D.dilation.workspace))) ℂ :=
  ⟨gate (d := d) (w := D.dilation.workspace) 1 (base D).val,
    mem_unitaryGroup_iff.mpr (gate_unit _ _ (by simp) (Unitary.coe_mul_star_self _))⟩

def preparation : unitaryGroup (Fin (d * (3*D.dilation.workspace))) ℂ :=
  ⟨gate (d := d) (w := D.dilation.workspace) turn 1,
    mem_unitaryGroup_iff.mpr (gate_unit _ _ turn_unitary (by simp))⟩

theorem initialized :
    (preparation D).val * zeroEmbedding d (blank D) = HeavySourceEstimate.Layout.J D.dilation := by
  ext i j : 1
  have col : layout d D.dilation.workspace (finProdFinEquiv (j,blank D)) =
      (0,finProdFinEquiv (j,D.dilation.blank)) := by
    simp [blank,layout]
  simp only [Matrix.mul_apply,zeroEmbedding,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,preparation,gate,Matrix.submatrix_apply,col,Matrix.kroneckerMap_apply,
    turn_zero,HeavySourceEstimate.Layout.J,NativeGuessRepair.init,
    OwfCommit.NativeGuessRepair.flagVector,Matrix.one_apply,PhysicalReadout.Dilation.init,
    HeavySourceEstimate.Layout.inputLayout]
  rfl

open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

private theorem selected :
    OwfCommit.GroupedRepair.select (flag D) true =
      gate (d := d) (w := D.dilation.workspace) (OwfCommit.NativeGuessRepair.flagProjector 0) 1 +
      gate (d := d) (w := D.dilation.workspace) (OwfCommit.NativeGuessRepair.flagProjector 2)
        (OwfCommit.GroupedRepair.select (readout D) true) := by
  ext i j : 1
  let l := layout d D.dilation.workspace
  by_cases h : i = j
  · subst j
    obtain ⟨⟨a,b⟩,rfl⟩ := (layout d D.dilation.workspace).symm.surjective i
    simp only [Equiv.apply_symm_apply,OwfCommit.GroupedRepair.select, Matrix.diagonal_apply,ite_true,Matrix.add_apply,gate,
      Matrix.submatrix_apply,OwfCommit.NativeGuessRepair.flagProjector,flag]
    fin_cases a <;> cases h : readout D b <;> simp [h]
  · have ne : (l i).1 ≠ (l j).1 ∨ (l i).2 ≠ (l j).2 := by
      by_contra! eq
      exact h (l.injective (Prod.ext eq.1 eq.2))
    unfold l at ne
    rcases ne with ne|ne <;> simp [OwfCommit.GroupedRepair.select, h, gate,
      OwfCommit.NativeGuessRepair.flagProjector,
      Matrix.diagonal_apply, Matrix.one_apply, ne]

theorem projected :
    (testA D.dilation).op = GroupedRepair.projector (rotation D) (flag D) true := by
  have h : (base D).valᴴ * (base D).val = 1 := Unitary.coe_star_mul_self _
  rw [GroupedRepair.projector, selected]
  simp only [rotation,gate,Matrix.mul_add,Matrix.add_mul,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul,Matrix.mul_one,h]
  rfl

end
end OwfCommit.EstimatorCircuit
