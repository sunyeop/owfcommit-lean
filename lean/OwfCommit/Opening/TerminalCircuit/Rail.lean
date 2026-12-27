import OwfCommit.Opening.OpeningTerminalRail
import OwfCommit.Opening.OpeningTerminalScore

/-! The physical control and scratch wires implement the two-arm matrix.
Only the control wire is observed after uncomputing the upper arm. -/
namespace OwfCommit.TerminalCircuitRail

open ClassicalInteraction Matrix ProverResponseLaw SimulatorCost FiniteGateSet
open OpeningNativeControl OpeningTerminalRail EdgeDephasing
open OpeningControlledGate (Word)
open NPLocalResponse (select_intertwines)
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200
open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_gram
  from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet
open private OwfCommit.ResponseMeasurement.proj_star OwfCommit.ResponseMeasurement.proj_sq
  from OwfCommit.Quantum.ResponseMeasurement

abbrev Both (q : ℕ) := Fin (2^q) ⊕ Fin (2^q)

def axis (q : ℕ) : Fin (Fintype.card (Both q)) ≃ Both q := (Fintype.equivFin _).symm

variable {q : ℕ}

def forget (i : Fin (2^(q+2))) : Fin (2^q) :=
  basis q (fun j => (basis _).symm i (dataWire j))

@[simp] theorem forget_encoding (b : Bool) (i : Fin (2^q)) :
    forget (encoding b i) = i := by
  obtain ⟨x,rfl⟩ := (basis q).surjective i
  simp [forget]

def accept (i : Fin (2^(q+2))) : Bool := ! (basis _).symm i (enableWire q)

theorem distinct (i j : Fin (2^q)) :
    encoding false i ≠ encoding true j := by
  intro same
  have test := congrArg (accept (q := q)) same
  simp [accept] at test

def sector (q : ℕ) : Fin (Fintype.card (Both q)) ↪ Fin (2^(q+2)) where
  toFun i := Sum.elim (encoding false) (encoding true) (axis q i)
  inj' := by
    intro i j h
    dsimp only at h
    apply (axis q).injective
    generalize axis q i = x at h ⊢
    generalize axis q j = y at h ⊢
    rcases x with a | a <;> rcases y with b | b
    · exact congrArg Sum.inl ((encoding false).injective h)
    · exact (distinct _ _ h).elim
    · exact (distinct _ _ h.symm).elim
    · exact congrArg Sum.inr ((encoding true).injective h)

local notation "J" => insert (sector q)
local notation "B[" b "]" => insert (encoding (q := q) b)

def stack (A B : Operator (2^q)) : Matrix (Fin (Fintype.card (Both q))) (Fin (2^q)) ℂ :=
  Matrix.of fun i => Sum.elim A B (axis q i)

theorem stack_columns (A B : Operator (2^q)) :
    J * stack A B = B[false] * A + B[true] * B := by
  ext i j : 1
  rw [Matrix.mul_apply,← (axis q).symm.sum_comp,Fintype.sum_sum_type,Matrix.add_apply,
    Matrix.mul_apply,Matrix.mul_apply]
  simp only [stack,Matrix.of_apply,ProverResponseLaw.insert,sector,Function.Embedding.coeFn_mk,
    Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr]

theorem scalar : (Real.sqrt (1/2) : ℂ) = invSqrtTwo := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),Real.sqrt_one,one_div]
  rfl

theorem prepared (U : Word q) {w : ℕ} (A : Matrix (Fin (2^q)) (Fin w) ℂ) :
    run (prepareWord U) * (B[false] * A) =
      J * (Real.sqrt (1/2) • (stack 1 (run U) * A)) := by
  rw [← Matrix.mul_assoc,prepare_columns,Matrix.mul_smul,← Matrix.mul_assoc J,
    stack_columns,Matrix.mul_one]
  conv_rhs => rw [← Matrix.smul_mul,smul_add]
  have eq {d e : ℕ} (M : Matrix (Fin d) (Fin e) ℂ) :
      Real.sqrt (1/2) • M = invSqrtTwo • M := by
    ext i j : 1
    simp only [Matrix.smul_apply,Complex.real_smul,scalar,smul_eq_mul]
  simp only [eq]
  rfl

theorem lower (b : Bool) :
    selectionProjector accept * B[b] = if b then 0 else B[false] := by
  have h := select_intertwines (encoding (q := q) b) accept (fun _ => !b)
    (fun i => by simp [accept])
  rw [h]
  cases b <;> simp [selectionProjector,Matrix.diagonal_one]

theorem selected (U : Word q) (b : Bool) :
    selectionProjector accept * run (readWord U) * B[b] =
      invSqrtTwo • (B[false] * if b then (run U)ᴴ else 1) := by
  rw [Matrix.mul_assoc,read_columns,← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,lower false,lower true]
  simp only [ite_true,Bool.false_eq_true,ite_false,smul_zero,add_zero,Matrix.smul_mul]
  cases b <;> rfl

theorem read (U : Word q) :
    selectionProjector accept * run (readWord U) * J =
      invSqrtTwo • (B[false] * (stack 1 (run U))ᴴ) := by
  ext i j : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert,Matrix.smul_apply]
  conv_rhs => arg 2; rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,stack,Matrix.of_apply,sector,Function.Embedding.coeFn_mk]
  cases h : axis q j with
  | inl x =>
    have eq := congrFun (congrFun (selected U false) i) x
    rw [OwfCommit.NativeResponseSectors.multiply_insert,Matrix.smul_apply] at eq
    conv_rhs at eq => arg 2; rw [Matrix.mul_apply]
    simpa only [Sum.elim_inl,Matrix.one_apply,ite_false,Bool.false_eq_true,apply_ite,star_one,star_zero,eq_comm] using eq
  | inr x =>
    have eq := congrFun (congrFun (selected U true) i) x
    rw [OwfCommit.NativeResponseSectors.multiply_insert,Matrix.smul_apply] at eq
    conv_rhs at eq => arg 2; rw [Matrix.mul_apply]
    exact eq

theorem restricted (U : Word q) :
    Jᴴ * ((run (readWord U))ᴴ * selectionProjector accept * run (readWord U)) * J =
      (1 / 2 : ℝ) • (stack 1 (run U) * (stack 1 (run U))ᴴ) := by
  let F := selectionProjector accept * run (readWord U) * J
  have gram : Jᴴ * ((run (readWord U))ᴴ * selectionProjector accept * run (readWord U)) * J =
      Fᴴ * F := by
    simp only [F,Matrix.conjTranspose_mul,OwfCommit.ResponseMeasurement.proj_star,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (selectionProjector accept) (selectionProjector accept),OwfCommit.ResponseMeasurement.proj_sq]
  rw [gram,show F = _ from read U,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc B[false]ᴴ,OwfCommit.NativeResponseSectors.insert_gram,Matrix.one_mul]
  have real : star invSqrtTwo = invSqrtTwo := by simp [invSqrtTwo]
  rw [real,smul_smul,OwfCommit.FiniteGateSet.scale_square]
  ext i j : 1
  simp [Matrix.smul_apply,Complex.real_smul]

end
end OwfCommit.TerminalCircuitRail
