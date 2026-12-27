import OwfCommit.Recording.TrialSubspace.Read

/-! Coherent read and uncomputation. The two tests inside a repair
measure one predicate each, preserving coherence within each bin. -/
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

variable {d D k t s u : ℕ} {Z X : Type} [Fintype Z] [DecidableEq Z] [Fintype X]

def rotate (F : Run Unit D k t) (M : Run Z D k s) (B : Run Unit D k u) :
    Run Z D k (t+(s+u)) :=
  seq F fun _ => seq M fun z => changeLabel B fun _ => z

theorem gate_pull (U : unitaryGroup (Fin d) ℂ) (E : Unit → Operator d) :
    ipull (applyGate U) E = (U : Operator d)ᴴ * E () * (U : Operator d) := by
  change (∑ _ : Unit, ∑ _ : Fin 1, (U : Operator d)ᴴ * E () * (U : Operator d)) = _
  rw [Fintype.sum_unique, Fintype.sum_unique]

theorem rotate_exact (e : Fin d ↪ Fin D) (U : unitaryGroup (Fin d) ℂ)
    (read : Fin d → Z) (F : Run Unit D k t) (M : Run Z D k s) (B : Run Unit D k u)
    (hf : Exact e F.plan t (applyGate U)) (hm : Reads e read M)
    (hb : Exact e B.plan u (applyGate (star U))) :
    Exact e (rotate F M B).plan (t+(s+u)) (GroupedRepair.measure U read) := by
  intro E
  unfold rotate
  rw [eval_seq, hf, gate_pull, eval_seq, hm]
  unfold Exact at hb
  simp only [eval_changeLabel, hb, gate_pull, Function.comp_apply]
  simp only [ipull,
    GroupedRepair.measure, Fintype.sum_unique, GroupedRepair.projector,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

theorem rotate_test (e : Fin d ↪ Fin D) (U : unitaryGroup (Fin d) ℂ)
    (read : Fin d → Bool) (F : Run Unit D k t) (M : Run Bool D k s) (B : Run Unit D k u)
    (hf : Exact e F.plan t (applyGate U)) (hm : Reads e read M)
    (hb : Exact e B.plan u (applyGate (star U)))
    (P : Projection d) (op : P.op = GroupedRepair.projector U read true) :
    Exact e (rotate F M B).plan (t+(s+u)) P.instrument := by
  have out (b : Bool) : P.outcome b = GroupedRepair.projector U read b := by
    cases b with
    | true => exact op
    | false =>
      have complement :
          OwfCommit.GroupedRepair.select read false =
            1 - OwfCommit.GroupedRepair.select read true := by
        ext i j : 1
        by_cases h : i = j
        · subst j
          cases b : read i <;> simp [OwfCommit.GroupedRepair.select, b]
        · simp [OwfCommit.GroupedRepair.select, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      change 1 - P.op = _
      rw [op, GroupedRepair.projector, GroupedRepair.projector, complement,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        show (U : Operator d)ᴴ * (U : Operator d) = 1 from Unitary.coe_star_mul_self U]
  intro E
  rw [rotate_exact e U read F M B hf hm hb E]
  simp only [ipull, GroupedRepair.measure, Projection.instrument, out]

theorem self_reverse (I : Instrument X d) : star (forward I) = forward I := by
  apply Subtype.ext
  exact TrialWireUnitary.unitary_adjoint I

theorem grouped_exact (I : Instrument X d) (e : Fin (localDim I) ↪ Fin D)
    (read : Fin (localDim I) → Z) (F : Run Unit D k t) (M : Run Z D k s)
    (hf : Exact e F.plan t (applyGate (forward I))) (hm : Reads e read M) :
    Exact e (rotate F M F).plan (t+(s+t)) (GroupedRepair.measure (forward I) read) :=
  rotate_exact e _ read F M F hf hm (by rw [self_reverse]; exact hf)

def accepted (I : Instrument X d) (accept : X → Bool) (i : Fin (localDim I)) : Bool :=
  (TrialDilation.readLabel I i).any accept

theorem good_exact (I : Instrument X d) (e : Fin (localDim I) ↪ Fin D)
    (accept : X → Bool) (F : Run Unit D k t) (M : Run Bool D k s)
    (hf : Exact e F.plan t (applyGate (forward I))) (hm : Reads e (accepted I accept) M) :
    Exact e (rotate F M F).plan (t+(s+t)) (good I accept).instrument :=
  rotate_test e _ _ F M F hf hm (by rw [self_reverse]; exact hf) _ rfl

def matchesBlank (I : Instrument X d) (read : Fin d → Z) (z : Z) (i : Fin (localDim I)) : Bool :=
  decide ((finProdFinEquiv.symm i).2 = InstrumentDilation.blank I ∧
    read (finProdFinEquiv.symm i).1 = z)

omit [Fintype Z] in
private theorem slot_select (I : Instrument X d) (read : Fin d → Z) (z : Z) :
    OwfCommit.GroupedRepair.select (matchesBlank I read z) true =
      init I * OwfCommit.GroupedRepair.select read z * (init I)ᴴ := by
  ext x y : 1
  obtain ⟨⟨p,i⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨q,j⟩,rfl⟩ := finProdFinEquiv.surjective y
  simp only [OwfCommit.GroupedRepair.select, Matrix.mul_apply,
    Matrix.conjTranspose_apply, init, InstrumentDilation.zeroEmbedding, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, ite_and, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Matrix.diagonal_apply, matchesBlank, Equiv.symm_apply_apply, decide_eq_true_eq]
  by_cases hi : i = InstrumentDilation.blank I <;> by_cases hj : j = InstrumentDilation.blank I <;>
    by_cases hp : p = q <;> simp_all <;> grind

private theorem adjoint_on_init (I : Instrument X d) (U : unitaryGroup (Fin d) ℂ)
    (V : unitaryGroup (Fin (localDim I)) ℂ)
    (h : (V : Operator (localDim I)) * init I = init I * (U : Operator d)) :
    (V : Operator (localDim I))ᴴ * init I = init I * (U : Operator d)ᴴ := by
  have h' := congrArg (fun M => (V : Operator (localDim I))ᴴ * M * (U : Operator d)ᴴ) h
  rw [← Matrix.mul_assoc, show (V : Operator (localDim I))ᴴ * (V : Operator (localDim I)) = 1 from
    Unitary.coe_star_mul_self V, Matrix.one_mul, Matrix.mul_assoc _ (init I * _),
    Matrix.mul_assoc (init I), show (U : Operator d) * (U : Operator d)ᴴ = 1 from
      Unitary.coe_mul_star_self U, Matrix.mul_one] at h'
  exact h'.symm

omit [Fintype Z] in
theorem observed_exact (I : Instrument X d) (e : Fin (localDim I) ↪ Fin D)
    (U : unitaryGroup (Fin d) ℂ) (V : unitaryGroup (Fin (localDim I)) ℂ)
    (read : Fin d → Z) (z : Z)
    (F : Run Unit D k t) (M : Run Bool D k s) (B : Run Unit D k u)
    (hf : Exact e F.plan t (applyGate V)) (hm : Reads e (matchesBlank I read z) M)
    (hb : Exact e B.plan u (applyGate (star V)))
    (h : (V : Operator (localDim I)) * init I = init I * (U : Operator d)) :
    Exact e (rotate F M B).plan (t+(s+u))
      (observed I (damage U read z)).instrument := by
  apply rotate_test e V _ F M B hf hm hb
  have eq : (damage U read z).op = GroupedRepair.projector U read z := by
    have decider : (fun a b : Z => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Z) :=
      Subsingleton.elim _ _
    change (U : Operator d)ᴴ * @OwfCommit.GroupedRepair.select d Z
      (fun a b => Classical.propDecidable (a = b)) read z * (U : Operator d) = _
    rw [decider]
    rfl
  have left := adjoint_on_init I U V h
  have right := congrArg Matrix.conjTranspose left
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at right
  change init I * (damage U read z).op * (init I)ᴴ = _
  rw [eq, GroupedRepair.projector, GroupedRepair.projector, slot_select,
    ← Matrix.mul_assoc (V : Operator (localDim I))ᴴ,
    ← Matrix.mul_assoc (V : Operator (localDim I))ᴴ, left, Matrix.mul_assoc _ (init I)ᴴ, right]
  simp only [Matrix.mul_assoc]

end
end OwfCommit.TrialSubspace
