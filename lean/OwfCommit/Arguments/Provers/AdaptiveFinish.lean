import OwfCommit.Arguments.Provers.OpeningAttack

/-! The physical opening suffix after a finite native action. Its next
Kraus family uses the measured outcome and can reject it entirely. -/
namespace OwfCommit.NPAdaptiveFinish

open Matrix ClassicalInteraction ProverInstruments SourceRootReadout SourceStopExecution NPOpeningAttack
open scoped Classical ComplexOrder MatrixOrder ENNReal
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d e : ℕ}

def reject (d e : ℕ) : Preparation d e where
  rank := 0
  kraus a := a.elim0
  residual := by simpa using (Matrix.PosSemidef.one (n := Fin d) (R := ℂ))

def chosen (K : Option (Preparation d e)) : Preparation d e := K.getD (reject d e)

@[simp] theorem chosen_none_apply (ρ : Operator d) : (chosen (e := e) none).apply ρ = 0 := by
  simp [chosen,reject,Preparation.apply]

def applyLinear (K : Preparation d e) : Operator d →ₗ[ℂ] Operator e where
  toFun := K.apply
  map_add' X Y := by simp [Preparation.apply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' a X := by simp [Preparation.apply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

section Instrument

variable {A : Type} [Fintype A] (I : Instrument A d) (next : A → Option (Preparation d e))

private abbrev Paths := Σ a, Fin (I.rank a) × Fin (chosen (next a)).rank

private def coords : Fin (Fintype.card (Paths I next)) ≃ Paths I next := (Fintype.equivFin _).symm

private def productKraus (x : Paths I next) : Matrix (Fin e) (Fin d) ℂ :=
  (chosen (next x.1)).kraus x.2.2 * I.kraus x.1 x.2.1

private theorem total_gram :
    (∑ x, (productKraus I next x)ᴴ * productKraus I next x) =
      ∑ a : A, ∑ i : Fin (I.rank a), (I.kraus a i)ᴴ *
        (∑ j, ((chosen (next a)).kraus j)ᴴ * (chosen (next a)).kraus j) * I.kraus a i := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [productKraus,Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

/-- Keep the native outcome and both hidden Kraus indices in each path.
Refusing an outcome gives it an empty preparation family. -/
def afterInstrument : Preparation d e where
  rank := Fintype.card (Paths I next)
  kraus x := productKraus I next (coords I next x)
  residual := by
    rw [(coords I next).sum_comp (fun x => (productKraus I next x)ᴴ * productKraus I next x),total_gram]
    let G (a : A) : Operator d := ∑ j, ((chosen (next a)).kraus j)ᴴ * (chosen (next a)).kraus j
    change (1 - ∑ a : A, ∑ i : Fin (I.rank a), (I.kraus a i)ᴴ * G a * I.kraus a i).PosSemidef
    have total : (1 - ∑ a : A, ∑ i : Fin (I.rank a), (I.kraus a i)ᴴ * G a * I.kraus a i) =
        ∑ a : A, ∑ i : Fin (I.rank a), (I.kraus a i)ᴴ * (1-G a) * I.kraus a i := by
      simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Finset.sum_sub_distrib,I.complete]
    rw [total]
    exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_sum _ fun i _ =>
      (chosen (next a)).residual.conjTranspose_mul_mul_same (I.kraus a i)

/-- The composition law holds for arbitrary matrices, before choosing
any normalized input or conditioning on a nonzero outcome. -/
theorem afterInstrument_apply (ρ : Operator d) :
    (afterInstrument I next).apply ρ = ∑ a, (chosen (next a)).apply (branchOperator I a ρ) := by
  change (∑ x, productKraus I next (coords I next x) * ρ * (productKraus I next (coords I next x))ᴴ) = _
  rw [(coords I next).sum_comp (fun x => productKraus I next x * ρ * (productKraus I next x)ᴴ),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [productKraus,branchOperator,Matrix.conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

theorem afterInstrument_weighted (ρ : State d) :
    (afterInstrument I next).apply ρ.density = ∑ a, (Quantum.law I ρ a).toReal •
      (chosen (next a)).apply (Quantum.posterior I ρ a).density := by
  rw [afterInstrument_apply]
  apply Finset.sum_congr rfl
  intro a _
  change applyLinear (chosen (next a)) (branchOperator I a ρ.density) =
    (Quantum.law I ρ a).toReal • applyLinear (chosen (next a)) (Quantum.posterior I ρ a).density
  rw [show branchOperator I a ρ.density =
    (Quantum.law I ρ a).toReal • (Quantum.posterior I ρ a).density from (Quantum.posterior_weight I ρ a).symm,
    LinearMap.map_smul_of_tower]

end Instrument

section NativeAction

variable {C : Type} (U : Action C d) (next : Message → C → Option (Preparation d e))

/-- Index the continuation by the original outcome, preserving distinct
native paths that happen to report the same classical message. -/
theorem afterInstrument_action_weighted (finish : Fin U.outcomes → Option (Preparation d e)) (ρ : State d) :
    (afterInstrument U.instrument finish).apply ρ.density = ∑ a,
      (U.outcomeLaw ρ a).toReal • (chosen (finish a)).apply (U.posterior ρ a).density := by
  rw [afterInstrument_apply]
  apply Finset.sum_congr rfl
  intro a _
  change applyLinear (chosen (finish a)) (U.branch ρ a) =
    (U.outcomeLaw ρ a).toReal • applyLinear (chosen (finish a)) (U.posterior ρ a).density
  rw [← U.weighted_posterior ρ a,LinearMap.map_smul_of_tower]

private def afterReport (a : Fin U.outcomes) : Option (Preparation d e) :=
  (U.report a).bind (fun (m,c) => next m c)

/-- Run the actual native action, then apply the opening preparation
selected by its report. Abort and refused reports produce zero. -/
def afterAction : Preparation d e := afterInstrument U.instrument (afterReport U next)

theorem afterAction_apply (ρ : Operator d) :
    (afterAction U next).apply ρ =
      ∑ a, (chosen (afterReport U next a)).apply (branchOperator U.instrument a ρ) :=
  afterInstrument_apply U.instrument (afterReport U next) ρ

theorem afterAction_weighted (ρ : State d) :
    (afterAction U next).apply ρ.density = ∑ a,
      (U.outcomeLaw ρ a).toReal • (chosen (afterReport U next a)).apply (U.posterior ρ a).density := by
  exact afterInstrument_action_weighted U (afterReport U next) ρ

theorem expectation_map {X Y : Type} [Fintype X] (μ : PMF X) (f : X → Y) (score : Y → Operator e) :
    (∑' y, ((μ.map f) y).toReal • score y) = ∑ x, (μ x).toReal • score (f x) := by
  let values := Finset.univ.image f
  have outside (y : Y) (missing : y ∉ values) : (μ.map f) y = 0 := by
    rw [PMF.map_apply]
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    have neq : y ≠ f x := fun same => missing (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,same.symm⟩)
    simp [neq]
  rw [tsum_eq_sum (s := values) (fun y missing => by simp [outside y missing])]
  simp only [PMF.map_apply,tsum_fintype]
  have atoms (y : Y) : (∑ x, if y = f x then μ x else 0).toReal =
      ∑ x, if y = f x then (μ x).toReal else 0 := by
    rw [ENNReal.toReal_sum (fun x _ => by split <;> simp [μ.apply_ne_top])]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp
  simp only [atoms,Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single_of_mem (f x) (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)]
  · simp
  · intro y _ different
    simp [different]

/-- The prechallenge output is the expectation under the action's
actual report/posterior PMF. Equal reports are allowed to coalesce, and
zero-probability outcomes require no normalization convention. -/
theorem afterAction_run (ρ : State d) :
    (afterAction U next).apply ρ.density =
      ∑' out, ((U.run ρ) out).toReal •
        out.elim 0 (fun (m,c,σ) => (chosen (next m c)).apply σ.density) := by
  rw [afterAction_weighted,Action.run,expectation_map]
  apply Finset.sum_congr rfl
  intro a _
  rcases h : U.report a with _ | ⟨m,c⟩ <;> simp [afterReport,h]

end NativeAction
end
end OwfCommit.NPAdaptiveFinish
