import OwfCommit.Recording.TrialSubspace.Preparation
import OwfCommit.Recording.RootCircuit.Dual
import OwfCommit.Recording.TrialSubspace.Align

/-! Decode the initialized subspace and replace the remaining mass by
the maximally mixed sender. This erasure preserves coherence of all
states prepared on the initialized subspace. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open RootCircuitDual (trace_ext trace_sandwich)
open StateRecoveryChannel (channel)

open private OwfCommit.GroupedRepair.select OwfCommit.GroupedRepair.select_sq
  OwfCommit.GroupedRepair.select_star from OwfCommit.Recording.GroupedRepair

variable {d D k w s : ℕ}
def average (M : Operator d) : ℂ := (M * StateRecoveryChannel.blank d).trace

theorem average_eq (M : Operator d) : average M = (d : ℂ)⁻¹ * M.trace := by
  rw [average, StateRecoveryChannel.blank, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]

theorem cpull_trace (C : OutputChannel.Channel (d*w) d) (M : Operator d)
    (ρ : Operator (d*w)) : (cpull C M * ρ).trace = (M * C.apply ρ).trace := by
  simp only [cpull, OutputChannel.Channel.apply, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, trace_sandwich]

theorem mixed_pull (B : Matrix (Fin (d*w)) (Fin d) ℂ) (iso : Bᴴ * B = 1) (M : Operator d) :
    cpull (channel B iso) M = B * M * Bᴴ + average M • (1 - B*Bᴴ) := by
  apply trace_ext
  intro ρ
  rw [cpull_trace, StateRecoveryChannel.apply]
  have eq (N : Operator d) :
      (B * N * Bᴴ * ρ).trace = (N * (Bᴴ * ρ * B)).trace := by
    simpa only [Matrix.conjTranspose_conjTranspose] using trace_sandwich Bᴴ N ρ
  have tr : (B * Bᴴ * ρ).trace = (Bᴴ * ρ * B).trace := by
    simpa only [Matrix.mul_one, Matrix.one_mul] using eq 1
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_sub, eq, tr, smul_eq_mul, smul_eq_mul, average]
  exact congrArg (_ + ·) (mul_comm _ _)

def Mixes (e : Fin d ↪ Fin D) (P : Run Unit D k s) : Prop :=
  ∀ M : Unit → Operator D, (eval P.plan s [] M).submatrix e e =
    average ((M ()).submatrix e e) • (1 : Operator d)

def mixedDecoder (R : Run Unit D k 1) (M : Run Bool D k 1) (W : Run Unit D k 1)
    (X : Run Unit D k s) : Run Unit D k (1+(1+(1+s))) :=
  seq R fun _ => seq M fun b => seq W fun _ => if b then idle () else X

private theorem blank_extend (z : Fin w) (M : Operator d) :
    let B := InstrumentDilation.zeroEmbedding d z
    (B * Bᴴ)ᴴ * extend w M * (B * Bᴴ) = B * M * Bᴴ := by
  intro B
  have h : Bᴴ * extend w M * B = M := by
    ext i j : 1
    simp [B, InstrumentDilation.zeroEmbedding, Matrix.mul_apply, ite_mul, mul_ite]
    simpa [extend,HeavyWorkspaceSender.Layout.product] using HeavyWorkspaceSender.Layout.extend_entry
      (HeavyWorkspaceSender.Layout.product d w)
      (HeavyWorkspaceSender.Layout.product d w) M i j z z
  calc
    _ = B * (Bᴴ * extend w M * B) * Bᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [h]

private theorem other_extend (z : Fin w) (c : ℂ) :
    let B := InstrumentDilation.zeroEmbedding d z
    let P := OwfCommit.GroupedRepair.select (isBlank (d := d) z) false
    Pᴴ * extend w (c • (1 : Operator d)) * P = c • (1 - B * Bᴴ) := by
  intro B P
  have hm : extend w (c • (1 : Operator d)) = c • (1 : Operator (d*w)) := by
    let L := HeavyWorkspaceSender.Layout.product d w
    change Bank.up L (c • (1 : Operator d)) = c • (1 : Operator L.dim)
    rw [map_smul, Bank.up_one]
  have comp : P = 1 - B*Bᴴ := by
    rw [← blank_projector]
    ext i j : 1
    by_cases h : i = j
    · subst j
      cases eq : isBlank (d := d) z i <;> simp [P, OwfCommit.GroupedRepair.select, eq]
    · simp [P, OwfCommit.GroupedRepair.select, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [hm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    show Pᴴ = P from OwfCommit.GroupedRepair.select_star _ _,
    show P * P = P from OwfCommit.GroupedRepair.select_sq _ _, comp]

theorem decoder_exact (e : Fin d ↪ Fin D) (a : Fin (d*w) ↪ Fin D)
    (B : Matrix (Fin (d*w)) (Fin d) ℂ) (iso : Bᴴ * B = 1) (z : Fin w)
    (V : unitaryGroup (Fin (d*w)) ℂ) (R : Run Unit D k 1) (M : Run Bool D k 1)
    (W : Run Unit D k 1) (X : Run Unit D k s)
    (hv : (V : Operator (d*w)) * InstrumentDilation.zeroEmbedding d z = B)
    (hr : Exact a R.plan 1 (applyGate (star V)))
    (hm : Reads a (isBlank z) M) (hw : Resets e a W) (hx : Mixes e X) :
    Erases e a (channel B iso) (mixedDecoder R M W X) := by
  intro E
  let A := (E ()).submatrix e e
  let Z := InstrumentDilation.zeroEmbedding d z
  let U : Operator (d*w) := V
  have htrue : (eval (idle (k := k) (D := D) (t := s) ()).plan s [] E).submatrix e e = A := by
    simp [idle,A]
  unfold mixedDecoder
  rw [eval_seq,hr,gate_pull,eval_seq,hm,Fintype.sum_bool,eval_seq,eval_seq,hw,hw,
    ite_eq_left (rfl : true = true),ite_eq_right (by decide : ¬false = true),htrue,hx,blank_projector,
    blank_extend,other_extend,mixed_pull,Unitary.coe_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  change U * (Z * A * Zᴴ + average A • (1 - Z * Zᴴ)) * Uᴴ = _

  have unit : U * Uᴴ = 1 := Unitary.coe_mul_star_self V
  have col : U * Z = B := hv
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unit, ← col]
  simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end
end OwfCommit.TrialSubspace
