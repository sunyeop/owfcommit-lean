import OwfCommit.Recording.RepairBounds.Events

/-! Move each coarse observation into the physical register. Their
sum is the initialized range projection. The repair estimate applies
also to inputs that have left this range. -/
namespace OwfCommit.RepairBoundObservation

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate ExtractionBoundMass CHVPublicSchedule
open SourceRootReadout SourceStopExecution InstrumentComposition
open RepairBoundPlanes RepairBoundGentle UniformEstimateRepair CMSZCompletion
open PublicRepairSchedule (η δ)
open EstimateConcentrationRestore (score_sum_state)
open RepairBoundSelection
open private OwfCommit.HeavySourceEstimate.law_real from OwfCommit.Recording.HeavySources.SourceEstimate
open RepairBoundEvents
open InstrumentDilation (embed embed_isometry)
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {X Z : Type} [Fintype X] [Fintype Z] (I : Instrument X d)

def lift (D : Projection d) : Projection (space I) := inRange (embed I) (embed_isometry I) D

theorem lift_action (D : Projection d) (τ : Operator (space I)) :
    push (lift I D).op τ = load I (push D.op (sandwich (embed I)ᴴ τ)) := by
  simp only [lift,inRange,load,sandwich,push,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem lift_load (D : Projection d) (σ : Operator d) :
    push (lift I D).op (load I σ) = load I (push D.op σ) := by
  rw [lift_action]
  have eq : sandwich (embed I)ᴴ (load I σ) = σ := by
    rw [load,sandwich,sandwich,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,embed_isometry,Matrix.one_mul,Matrix.mul_assoc,embed_isometry,Matrix.mul_one]
  rw [eq]

theorem compressed_le {τ : Operator (space I)} (pos : τ.PosSemidef) :
    (sandwich (embed I)ᴴ τ).trace.re ≤ τ.trace.re := by
  let B : Operator (space I) := embed I * (embed I)ᴴ
  have ad : Bᴴ = B := by simp [B]
  have sq : B*B = B := by
    unfold B
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (embed I) (embed I)ᴴ (embed I),
      embed_isometry,Matrix.mul_one]
  have h := trace_pos (push_pos (1-B) pos)
  rw [trace_gram,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,ad,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,sq,sub_self,sub_zero] at h
  rw [sandwich,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_cycle]
  change (B * τ).trace.re ≤ _
  simpa only [score,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,sub_nonneg] using h

variable (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Z)

theorem coarse_sub (τ : Operator (space I)) (pos : τ.PosSemidef) :
    (∑ z, (push (lift I (damage U read z)).op τ).trace.re) ≤ τ.trace.re := by
  have eq (z : Z) (σ : Operator d) :
      push (damage U read z).op σ = branchOperator (GroupedRepair.measure U read) z σ := by
    rw [damage_branch,push,(damage U read z).adjoint]
  simp only [lift_action,load_trace,eq,branch_mass]
  exact compressed_le I pos

variable (v : X → ℝ)

def combined (n : ℕ) (x : X) : Operator (space I) :=
  total (labelTest I (near v (η n) x)) (fun z => lift I (damage U read z))
    n (observedFar I v (η n) x)

theorem combined_score (n : ℕ) (x : X) (σ : Operator d) :
    score (combined I U read v n x) (load I σ) =
      ∑ z, score (far I v (η n) x)
        (branchOperator (repair I (damage U read z) (near v (η n) x) n) true
          (push (damage U read z).op σ)) := by
  rw [combined,total_score]
  apply Finset.sum_congr rfl
  intro z _
  rw [lift_load,observed_score,repair_eq,
    repairWith_true I _ _ _ _ _ _ (TrialDilation.forward_initialized I)]
  rfl

theorem combined_bound {n : ℕ} (hn : 0 < n)
    (repeat_bound : ∀ ρ : State d, score (repeatEffect I v (η n)) ρ.density ≤ δ n)
    (x : X) (ρ : State d) :
    score (combined I U read v n x) (load I ρ.density) ≤
      Fintype.card Z * (δ n + η n) + η n +
        (n:ℝ)*score (far I v (η n/2) x) ρ.density := by
  have local_bound (z : Z) (τ : Operator (space I)) (pos : τ.PosSemidef) :
      score (observedFar I v (η n) x)
        (push (labelTest I (near v (η n) x)).op (push (lift I (damage U read z)).op τ)) ≤
          δ n * (push (lift I (damage U read z)).op τ).trace.re := by
    rw [lift_action,load_trace]
    have ps : (sandwich (embed I)ᴴ τ).PosSemidef := pos.mul_mul_conjTranspose_same _
    exact (restriction I v _ x (push_pos _ ps)).trans (extend repeat_bound (push_pos _ ps))
  have h := total_bound _ _ hn (observed_test I v (η n) x) (coarse_sub I U read)
    local_bound (load_pos I ρ.positive)
  rw [rejected,load_trace,ρ.normalized,Complex.one_re,mul_one,mul_one] at h
  exact h

end
end OwfCommit.RepairBoundObservation
