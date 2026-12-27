import OwfCommit.Recording.TrialSubspace.Estimate
import OwfCommit.Recording.TrialSubspace.Mask

/-! An estimator may use a single reversible preparation on blank
ancillas. Its inverse and a joint zero test realize the return test. -/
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

open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

variable {d w D k t u s : ℕ}

def isBlank (z : Fin w) (i : Fin (d*w)) : Bool :=
  decide ((finProdFinEquiv.symm i).2 = z)

theorem blank_projector (z : Fin w) :
    OwfCommit.GroupedRepair.select (isBlank (d := d) z) true =
      InstrumentDilation.zeroEmbedding d z * (InstrumentDilation.zeroEmbedding d z)ᴴ := by
  ext x y : 1
  obtain ⟨⟨p,i⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨q,j⟩,rfl⟩ := finProdFinEquiv.surjective y
  simp only [OwfCommit.GroupedRepair.select, Matrix.mul_apply, Matrix.conjTranspose_apply,
    InstrumentDilation.zeroEmbedding, Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_and,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.diagonal_apply, isBlank, Equiv.symm_apply_apply, decide_eq_true_eq]
  by_cases hi : i = z <;> by_cases hj : j = z <;>
    by_cases hp : p = q <;> simp_all <;> grind

variable (e : Fin d ↪ Fin D) (a : Fin (d*w) ↪ Fin D)
    (B : Matrix (Fin (d*w)) (Fin d) ℂ) (z : Fin w)
    (V : unitaryGroup (Fin (d*w)) ℂ) (F : Run Unit D k t) (R : Run Unit D k u)
    (M : Run Bool D k s)

theorem prep_gate (h : ∀ i, a (finProdFinEquiv (i,z)) = e i)
    (hv : (V : Operator (d*w)) * InstrumentDilation.zeroEmbedding d z = B)
    (hf : Exact a F.plan t (applyGate V)) : Prepares e a B F := by
  intro E
  let L := InstrumentDilation.zeroEmbedding d z
  have useBlank (K : Operator D) : K.submatrix e e = Lᴴ * K.submatrix a a * L := by
    ext i j : 1
    simp [L, InstrumentDilation.zeroEmbedding, Matrix.mul_apply, mul_ite, ite_mul, h]
  rw [useBlank, hf, gate_pull, ← hv]
  simp only [L, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem return_test (Q : Projection (d*w)) (hq : Q.op = B * Bᴴ)
    (hv : (V : Operator (d*w)) * InstrumentDilation.zeroEmbedding d z = B)
    (hf : Exact a F.plan t (applyGate V))
    (hr : Exact a R.plan u (applyGate (star V)))
    (hm : Reads a (isBlank z) M) :
    Exact a (rotate R M F).plan (u+(s+t)) Q.instrument := by
  apply rotate_test a (star V) _ R M F hr hm (by rw [star_star]; exact hf)
  rw [hq, ← hv, GroupedRepair.projector, blank_projector]
  simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

section Estimate
variable (G : PhysicalReadout.Dilation d)
    (f : Fin (d * (3*G.workspace)) ↪ Fin D)
    (blank : Fin (3*G.workspace))
    (rotation preparation : unitaryGroup (Fin (d * (3*G.workspace))) ℂ)
    (flag : Fin (d * (3*G.workspace)) → Bool)
    (F₁ R₁ F₂ R₂ : Run Unit D k 1) (M₁ M₂ : Run Bool D k 1) (erase : Run Unit D k 1)

theorem estimate_gates (pairs : ℕ)
    (ha : ∀ i, f (finProdFinEquiv (i,blank)) = e i)
    (rot : (testA G).op = GroupedRepair.projector rotation flag true)
    (init : (preparation : Operator (d * (3*G.workspace))) *
      InstrumentDilation.zeroEmbedding d blank = Layout.J G)
    (hf₁ : Exact f F₁.plan 1 (applyGate rotation))
    (hr₁ : Exact f R₁.plan 1 (applyGate (star rotation)))
    (hm₁ : Reads f flag M₁)
    (hf₂ : Exact f F₂.plan 1 (applyGate preparation))
    (hr₂ : Exact f R₂.plan 1 (applyGate (star preparation)))
    (hm₂ : Reads f (isBlank blank) M₂)
    (he : Erases e f (StateRecoveryChannel.channel (Layout.J G) (Layout.J_iso G)) erase) :
    Exact e (estimate F₂ (rotate F₁ M₁ R₁) (rotate R₂ M₂ F₂) erase pairs).plan
      (1 + (scoredTicks 3 pairs + 1)) (estimator G pairs) :=
  estimate_exact G e f F₂ _ _ erase pairs
    (prep_gate e f _ blank preparation F₂ ha init hf₂)
    (rotate_test f rotation flag F₁ M₁ R₁ hf₁ hm₁ hr₁ _ rot)
    (return_test f _ blank preparation F₂ R₂ M₂ _ (Layout.Q_eq G) init hf₂ hr₂ hm₂) he

theorem estimate_cost (pairs : ℕ) :
    1 + (scoredTicks 3 pairs + 1) = 12*(pairs+1) + 2 := by
  rw [scoredTicks, ticks_eq, cleanupTicks_eq]
  ring

end Estimate

end
end OwfCommit.TrialSubspace
