import OwfCommit.Recording.RootCircuit.Plan
import OwfCommit.Recording.TrialSubspace.Base
import OwfCommit.Recording.Roots.RootRepairGate

/-! Duality for the sender register and for a freshly allocated local slot.
The tests here range over arbitrary complex matrices. -/
namespace OwfCommit.RootCircuitDual

open ClassicalInteraction Matrix MeasuredProgramPlan HeavyWorkspaceSender SourceRootReadout
open RepairOperation RootCircuitPlan
open TrialDilation (init)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {d D w k : ℕ} {X : Type} [Fintype X]

theorem trace_ext (M N : Operator d) (eq : ∀ ρ : Operator d, (M * ρ).trace = (N * ρ).trace) : M = N := by
  ext i j : 1
  simpa [Matrix.trace_mul_single] using eq (Matrix.single j i 1)

theorem trace_extend (L : Layout d w) (B : Operator d) (ρ : Operator L.dim) :
    (L.extend L B * ρ).trace = (B * L.reduce ρ).trace := by
  rw [← L.reduce_trace, L.reduce_left_mul]

theorem trace_sandwich (K : Matrix (Fin D) (Fin d) ℂ) (B : Operator D) (ρ : Operator d) :
    (Kᴴ * B * K * ρ).trace = (B * (K * ρ * Kᴴ)).trace := by
  simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_cycle (B * K) ρ Kᴴ).symm

theorem trace_pull (I : Instrument X d) (B : X → Operator d) (ρ : Operator d) :
    (ipull I B * ρ).trace = ∑ x, (B x * branchOperator I x ρ).trace := by
  simp only [ipull,branchOperator,Matrix.sum_mul,Matrix.trace_sum,Matrix.mul_sum,trace_sandwich]

theorem exact_matches (e : Fin d ↪ Fin D) (P : Plan X D k) (l : ℕ)
    (I : Instrument X d) (h : Exact e P l I) :
    Matches e P l (branchOperator I) := by
  intro B ρ
  rw [h,trace_pull]

variable (J : Instrument X d)

theorem trace_compress (M : Operator (localDim J)) (ρ : Operator d) :
    (compress J M * ρ).trace = (M * (init J * ρ * (init J)ᴴ)).trace := by
  rw [← trace_sandwich]
  have eq : compress J M = (init J)ᴴ * M * init J := by
    ext i j : 1
    simp [compress,blank,Matrix.mul_apply,init,InstrumentDilation.zeroEmbedding,ite_mul,mul_ite]
  rw [eq]

abbrev extendLocal (K : Operator d) : Operator (localDim J) :=
  (localLayout J).extend (localLayout J) K

theorem intertwine (K : Operator d) :
    extendLocal J K * init J = init J * K := by
  ext i j : 1
  obtain ⟨⟨u,a⟩,rfl⟩ := finProdFinEquiv.surjective i
  have right (i : Fin (localDim J)) : (extendLocal J K * init J) i j =
      extendLocal J K i (finProdFinEquiv (j,InstrumentDilation.blank J)) := by
    simp [Matrix.mul_apply,init,InstrumentDilation.zeroEmbedding,mul_ite]
  rw [right]
  simp only [extendLocal,localLayout,Layout.product,Layout.extend,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Matrix.kroneckerMap_apply,Matrix.one_apply]
  by_cases h : a = InstrumentDilation.blank J <;>
    simp [Matrix.mul_apply,init,InstrumentDilation.zeroEmbedding,h,ite_mul]

theorem estimate_init {A E : Type} [Fintype A] [Fintype E] (J : Instrument (Option A) d)
    (estimate : Unit → Instrument E d) (y : E) (ρ : Operator d) :
    branchOperator (RootRepairGate.activeEstimate J estimate ()) y (init J * ρ * (init J)ᴴ) =
      init J * branchOperator (estimate ()) y ρ * (init J)ᴴ := by
  change (∑ j : Fin ((estimate ()).rank y),
    extendLocal J ((estimate ()).kraus y j) * (init J * ρ * (init J)ᴴ) *
      (extendLocal J ((estimate ()).kraus y j))ᴴ) = _
  simp only [branchOperator,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  let K := (estimate ()).kraus y j
  let U := extendLocal J K
  calc
    _ = (U * init J) * ρ * (U * init J)ᴴ := by
      simp only [U,K,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      dsimp only [U]
      rw [intertwine]
      simp only [K,Matrix.conjTranspose_mul,Matrix.mul_assoc]


theorem record_matches {Z : Type} [Fintype Z] [DecidableEq Z]
    (read : Fin (localDim J) → Z) (repair : Z → Instrument Unit (localDim J))
    (e : Fin d ↪ Fin D) (P : Plan Z D k) (t : ℕ)
    (h : TrialSubspace.RecordExact J read repair e P t) :
    Matches e P t (fun z ρ => (localLayout J).reduce
      (branchOperator (repair z) () (branchOperator
        (GroupedRepair.measure (TrialDilation.forward J) read) z (init J * ρ * (init J)ᴴ)))) := by
  intro B ρ
  rw [h,trace_compress,Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← trace_extend]
  simp only [branchOperator,GroupedRepair.measure,Fintype.sum_unique,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [trace_sandwich]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]


end
end OwfCommit.RootCircuitDual
