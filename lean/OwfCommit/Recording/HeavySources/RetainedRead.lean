import OwfCommit.Recording.HeavySources.Preparation
import OwfCommit.Simulation.RetainedWorkspace
import OwfCommit.Quantum.PurifiedReadoutLaw

/-! A fresh source call on the common workspace may have every previously
used slot entangled with the sender. A blank selected slot suffices for the
actual unitary to return the native distribution on the sender marginal. -/
namespace OwfCommit.HeavyRetainedRead

open Matrix ClassicalInteraction ProverInstruments SourceStopExecution
open SourceRootReadout RetainedWorkspace
open scoped Classical ENNReal Kronecker ComplexOrder
noncomputable section

section Marginal

variable {m a e : ℕ} (layout : Fin m ≃ Fin a × Fin e)

/-- Keep the first register of a packed state. -/
def marginal (ρ : State m) : State a where
  density := reduced (ρ.density.submatrix layout.symm layout.symm)
  positive := reduced_pos _ (ρ.positive.submatrix _)
  normalized := by
    rw [PurifiedReadoutLaw.reduced_trace]
    exact (layout.symm.sum_comp (fun j => ρ.density j j)).trans ρ.normalized

theorem basis_marginal (ρ : State m) :
    (Quantum.basis ρ).map (fun j => (layout j).1) = Quantum.basis (marginal layout ρ) := by
  ext x
  rw [PMF.map_apply,tsum_fintype,← layout.symm.sum_comp,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,Quantum.basis_apply]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true,marginal,reduced,Matrix.sum_apply,Matrix.submatrix_apply,Complex.re_sum]
    exact (ENNReal.ofReal_sum_of_nonneg fun u _ =>
      (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := layout.symm (x,u)))).1).symm
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

private theorem state_ext {m : ℕ} {ρ σ : State m} (h : ρ.density = σ.density) : ρ = σ := by
  cases ρ; cases σ; congr

/-- Discarding the spectator commutes with a unitary on the first register. -/
theorem rotate_marginal (U : Matrix.unitaryGroup (Fin a) ℂ) (V : Matrix.unitaryGroup (Fin m) ℂ)
    (acts : (V : Operator m) = ((U : Operator a) ⊗ₖ (1 : Operator e)).submatrix layout layout)
    (ρ : State m) : marginal layout (Quantum.rotate V ρ) = Quantum.rotate U (marginal layout ρ) := by
  apply state_ext
  let K := (U : Operator a) ⊗ₖ (1 : Operator e)
  change reduced (((V : Operator m) * ρ.density * (V : Operator m)ᴴ).submatrix layout.symm layout.symm) =
    (U : Operator a) * reduced (ρ.density.submatrix layout.symm layout.symm) * (U : Operator a)ᴴ
  rw [acts]
  change reduced ((K.submatrix layout layout * ρ.density * (K.submatrix layout layout)ᴴ).submatrix _ _) = _
  rw [← Matrix.submatrix_mul_equiv _ _ layout.symm layout.symm layout.symm,
    ← Matrix.submatrix_mul_equiv _ _ layout.symm layout.symm layout.symm, ← Matrix.conjTranspose_submatrix]
  simp only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
  exact PurifiedReadoutLaw.reduced_initialize (U : Operator a) _

end Marginal

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ) (i : Fin W)

open private OwfCommit.RetainedWorkspace.layout from OwfCommit.Simulation.RetainedWorkspace

local notation "L" => (OwfCommit.RetainedWorkspace.layout J W r i)
private abbrev rails := (finProdFinEquiv : Fin d × Work J ≃ Fin (d * InstrumentDilation.workspace J)).symm

/-- Sender marginal after discarding both the current slot and all spectators. -/
def sender (ρ : State (dim J W r)) : State d := marginal (rails J) (marginal L ρ)

private theorem slot_at (a : Fin d) (z : Work J) (u : Fin (spectators J W r i)) :
    ((Fintype.equivFin (Register J W r)).symm ((L).symm (finProdFinEquiv (a,z),u))).2.1 i = z := by
  simp [OwfCommit.RetainedWorkspace.layout,split]
  exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a,z))

private theorem outside (ρ : State (dim J W r)) (h : BlankAt J W r i ρ.density)
    (a b : Fin d) (u v : Work J) (bad : u ≠ InstrumentDilation.blank J ∨ v ≠ InstrumentDilation.blank J) :
    (marginal L ρ).density (finProdFinEquiv (a,u)) (finProdFinEquiv (b,v)) = 0 := by
  simp only [marginal,reduced,Matrix.sum_apply,Matrix.submatrix_apply]
  apply Finset.sum_eq_zero
  intro z _
  let p := (L).symm (finProdFinEquiv (a,u),z)
  let q := (L).symm (finProdFinEquiv (b,v),z)
  have hh := h ((Fintype.equivFin _).symm p) ((Fintype.equivFin _).symm q)
  simp only [Equiv.apply_symm_apply] at hh
  apply hh
  simpa only [p,q,slot_at] using bad

/-- Blank support of the active slot determines its complete joint state
with the sender after the other registers are traced out. -/
theorem marginal_blank (ρ : State (dim J W r)) (h : BlankAt J W r i ρ.density) :
    marginal L ρ = HeavyBasisLaw.initialized J (sender J W r i ρ) := by
  apply state_ext
  let σ := marginal L ρ
  let z := InstrumentDilation.blank J
  have principal (a b : Fin d) :
      (sender J W r i ρ).density a b = σ.density (finProdFinEquiv (a,z)) (finProdFinEquiv (b,z)) := by
    change (reduced (σ.density.submatrix finProdFinEquiv finProdFinEquiv)) a b = _
    simp only [reduced, Matrix.sum_apply, Matrix.submatrix_apply]
    exact Finset.sum_eq_single z (fun k _ hk => outside J W r i ρ h a b k k (Or.inl hk)) (by simp)
  ext p q : 1
  obtain ⟨⟨a,u⟩,rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨b,v⟩,rfl⟩ := finProdFinEquiv.surjective q
  change σ.density _ _ = (TrialDilation.init J * (sender J W r i ρ).density *
    (TrialDilation.init J)ᴴ) _ _
  by_cases hu : u = z <;> by_cases hv : v = z
  · subst u; subst v
    simp [TrialDilation.init,InstrumentDilation.zeroEmbedding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,z,ite_mul,mul_ite,principal]
  · rw [outside J W r i ρ h a b u v (Or.inr hv)]
    simp [TrialDilation.init,InstrumentDilation.zeroEmbedding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,hv,z] at *
  · rw [outside J W r i ρ h a b u v (Or.inl hu)]
    simp [TrialDilation.init,InstrumentDilation.zeroEmbedding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,hu,z] at *
  · rw [outside J W r i ρ h a b u v (Or.inl hu)]
    simp [TrialDilation.init,InstrumentDilation.zeroEmbedding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,hu,hv,z] at *

/-- The full basis distribution of the selected data and workspace registers
is insensitive to correlations with all spectator registers. -/
theorem forward_basis (ρ : State (dim J W r)) (h : BlankAt J W r i ρ.density) :
    (Quantum.basis (Quantum.rotate (forward J W r i) ρ)).map (fun j => (L j).1) =
      Quantum.basis (Quantum.rotate (TrialDilation.forward J)
        (HeavyBasisLaw.initialized J (sender J W r i ρ))) := by
  rw [basis_marginal,rotate_marginal L (TrialDilation.forward J) (forward J W r i)
    (onSlot_eq J W r i _),marginal_blank J W r i ρ h]

/-- Read the actual forward gate on a stopped global state, including
all previously measured registers and their surviving correlations. -/
theorem forward_law (ρ : State (dim J W r)) (h : BlankAt J W r i ρ.density) :
    (Quantum.basis (Quantum.rotate (forward J W r i) ρ)).map
      (fun j => TrialDilation.readLabel J (L j).1) = (Quantum.law J (sender J W r i ρ)).map some := by
  change PMF.map (TrialDilation.readLabel J ∘ fun j => (L j).1) _ = _
  rw [← PMF.map_comp,forward_basis J W r i ρ h,HeavyBasisLaw.measure_forward]

end
end OwfCommit.HeavyRetainedRead
