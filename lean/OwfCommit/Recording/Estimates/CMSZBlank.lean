import OwfCommit.Recording.Estimates.CMSZCompletion
import OwfCommit.Recording.Roots.CommonRootReachSource

/-! Derive blank-sector support for each successful Kraus operator of
the finite CMSZ source repair, including its pulled-back coarse read. -/
namespace OwfCommit.CMSZBlank

open Matrix ClassicalInteraction ProverInstruments SourceRootReadout
open SourceStopExecution SourceStopExecution.Recorder HeavySourceEstimate
open UniformEstimateRepair CommonRootReachSource
open scoped Classical
noncomputable section

variable {d : ℕ} (inside : Fin d → Prop)

/-- Diagonal projection onto a designated set of physical basis states. -/
def sector : Projection d where
  op := diagonal fun i => if inside i then (1 : ℂ) else 0
  adjoint := by
    ext a b : 1
    by_cases eq : a = b
    · subst b
      by_cases good : inside a <;> simp [good]
    · simp [Matrix.conjTranspose_apply,eq,Ne.symm eq]
  idem := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    by_cases good : inside a <;> simp [good]

private theorem left_entry (K : Operator d) (a b : Fin d) :
    ((sector inside).op*K) a b = (if inside a then K a b else 0) := by
  by_cases good : inside a <;> simp [sector,Matrix.diagonal_mul,good]

private theorem right_entry (K : Operator d) (a b : Fin d) :
    (K*(sector inside).op) a b = (if inside b then K a b else 0) := by
  by_cases good : inside b <;> simp [sector,Matrix.mul_diagonal,good]

theorem noLeak_of_commutes (K : Operator d) (same : (sector inside).op*K = K*(sector inside).op) :
    NoLeak inside K := by
  intro a b off on
  have e := congrArg (fun M : Operator d => M a b) same
  simpa only [left_entry,right_entry,ite_eq_right off,ite_eq_left on] using e.symm

/-- For a Hermitian damage projector, preservation in the inward
direction suffices. Adjoint symmetry proves the other direction. -/
theorem commutes_of_noLeak (P : Projection d) (keeps : NoLeak inside P.op) :
    (sector inside).op*P.op = P.op*(sector inside).op := by
  ext a b : 1
  rw [left_entry,right_entry]
  by_cases ha : inside a <;> by_cases hb : inside b <;> simp [ha,hb]
  · have e := congrArg (fun M : Operator d => M a b) P.adjoint
    simpa only [Matrix.conjTranspose_apply,keeps b a hb ha,star_zero] using e.symm
  · exact (keeps a b ha hb).symm

theorem noLeak_mul {K L : Operator d} (first : NoLeak inside K) (second : NoLeak inside L) :
    NoLeak inside (K*L) := by
  intro a b off on
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : inside j
  · rw [first a j off h,zero_mul]
  · rw [second j b h on,mul_zero]

private theorem sector_entry (ρ : Operator d) (a b : Fin d) :
    CMSZCompletion.sandwich (sector inside).op ρ a b =
      (if inside a ∧ inside b then ρ a b else 0) := by
  unfold CMSZCompletion.sandwich
  rw [(sector inside).adjoint,right_entry,left_entry]
  by_cases ha : inside a <;> by_cases hb : inside b <;> simp [ha,hb]

theorem supported_iff (ρ : Operator d) : Supported inside ρ ↔
    CMSZCompletion.sandwich (sector inside).op ρ = ρ := by
  constructor
  · intro ready
    ext a b : 1
    rw [sector_entry]
    by_cases ha : inside a <;> by_cases hb : inside b
    · simp [ha,hb]
    · simp [hb,ready a b (Or.inr hb)]
    · simp [ha,ready a b (Or.inl ha)]
    · simp [ha,ready a b (Or.inl ha)]
  · intro eq a b off
    have entry := congrArg (fun M : Operator d => M a b) eq
    rw [sector_entry] at entry
    apply entry.symm.trans
    apply ite_eq_right
    intro h
    exact off.elim (fun h₁ => h₁ h.1) (fun h₂ => h₂ h.2)

/-- A supported completely positive branch has no off-sector entries
in any Kraus realization. Nonnegative diagonal terms cannot cancel. -/
theorem kraus_noLeak_of_supported {X : Type} [Fintype X] (I : Instrument X d) (x : X)
    (keeps : ∀ ρ, Supported inside ρ → Supported inside (branchOperator I x ρ))
    (k : Fin (I.rank x)) : NoLeak inside (I.kraus x k) := by
  intro a b off on
  let ρ : Operator d := diagonal fun j => if j = b then 1 else 0
  have ready : Supported inside ρ := by
    intro u v h
    by_cases eq : u = v
    · subst v
      have ne : u ≠ b := fun eq => h.elim (fun f => f (eq ▸ on)) (fun f => f (eq ▸ on))
      simp [ρ,ne]
    · simp [ρ,eq]
  have zeroEntry := keeps ρ ready a a (Or.inl off)
  have diagonalNorm (j : Fin (I.rank x)) :
      ((I.kraus x j * ρ * (I.kraus x j)ᴴ) a a).re = ‖I.kraus x j a b‖^2 := by
    rw [Matrix.mul_apply]
    simp only [ρ,Matrix.mul_diagonal,Matrix.conjTranspose_apply, mul_ite, mul_one,mul_zero,
      ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  have sumZero : ∑ j, ‖I.kraus x j a b‖^2 = 0 := by
    simpa only [branchOperator,Matrix.sum_apply,Complex.re_sum,Complex.zero_re,diagonalNorm] using
      congrArg Complex.re zeroEntry
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖I.kraus x j a b‖)).mp
    sumZero k (Finset.mem_univ k)
  exact norm_eq_zero.mp (by simpa using term)

/-- Each individual success Kraus of the actual finite repair followed
back to the coarse measurement keeps the designated blank sector. The
Hermitian damage needs only its one-sided support property. -/
theorem repair_kraus {Y : Type} [Fintype Y] (I : Instrument Y d)
    (D : Projection d) (predicate : Y → Bool) (fuel : ℕ)
    (estLocal : ∀ y k, (sector inside).op*I.kraus y k = I.kraus y k*(sector inside).op)
    (damageLocal : NoLeak inside D.op)
    (k : Fin ((repair I D predicate fuel).rank true)) :
    NoLeak inside ((repair I D predicate fuel).kraus true k * D.op) := by
  apply noLeak_mul inside _ damageLocal
  apply kraus_noLeak_of_supported inside (repair I D predicate fuel) true _ k
  intro ρ ready
  exact (supported_iff inside _).mpr (CMSZCompletion.repair_sector I (sector inside) D predicate fuel
    estLocal (commutes_of_noLeak inside D damageLocal) ρ ((supported_iff inside ρ).mp ready))

section Source

variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair
open private OwfCommit.SourceStopExecution.Quantum.projector from OwfCommit.Recording.SourceStopExecution

theorem damage_eq_pullback (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints) :
    (damage R.lookahead (R.read c g) z).op = pullback R c g z := by
  have same : @OwfCommit.GroupedRepair.select d (Record indices fingerprints)
      (fun a b => Classical.propDecidable (a = b)) (R.read c g) z =
      OwfCommit.SourceStopExecution.Quantum.projector (R.read c g) z := by
    unfold OwfCommit.GroupedRepair.select OwfCommit.SourceStopExecution.Quantum.projector
    congr 1
    funext a
    by_cases h : R.read c g a = z <;> simp [h]
  simpa only [damage,pullback,pull] using
    congrArg (fun P : Operator d => (R.lookahead : Operator d)ᴴ * P * (R.lookahead : Operator d)) same

/-- A physical source cycle with the finite CMSZ repair satisfies the
actual root-bank support interface. -/
theorem local_of_sourceRepair (score : Option (Fin estimates) → ℝ) (tolerance : ℝ) (fuel : ℕ)
    (installed : ∀ e c g z, R.repair e c g z = sourceRepair R score tolerance fuel e c g z)
    (estLocal : ∀ e k, (sector inside).op*R.estimate.kraus e k = R.estimate.kraus e k*(sector inside).op)
    (damageLocal : ∀ c g z, NoLeak inside (pullback R c g z)) : Local inside R where
  estimate e k := noLeak_of_commutes inside _ (estLocal e k)
  cycle e c g z k := by
    revert k
    rw [installed e c g z,← damage_eq_pullback R c g z]
    exact repair_kraus inside R.estimate _ _ fuel estLocal
      (by rw [damage_eq_pullback]; exact damageLocal c g z)

end Source
end
end OwfCommit.CMSZBlank
