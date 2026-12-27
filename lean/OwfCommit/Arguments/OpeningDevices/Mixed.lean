import OwfCommit.Recording.TrialSubspace.Finish

/-! Post-selection changes the reported coarse label. The recovery test
continues to use the original label. Both projections are diagonal in
the fine trial label, so one relation suffices for the two reads. -/
namespace OwfCommit.TrialSubspace.Bank

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open HeavyWorkspaceSender (Layout instrument)
open InstrumentDilation (embed workspace)
open TrialDilation (readLabel)
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

variable {d w : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]


open CandidateCheck (score piece FirstExact LastExact)
open private OwfCommit.TrialSubspace.Bank.pull_split from OwfCommit.Recording.TrialSubspace.Bank
open private OwfCommit.TrialSubspace.Bank.joint_score OwfCommit.TrialSubspace.Bank.split_one
  from OwfCommit.Recording.TrialSubspace.Finish

variable {L : Layout d w} {J : Instrument X d} {K : Instrument X L.dim}
    {E : Instrument Y d} {E' : Instrument Y L.dim}

section
variable [DecidableEq X]

private theorem refine_mask (I : Instrument X d) (f : Option X → Z) (q : Option X) (z : Z) :
    mask I id q * mask I f z =
      if f q = z then mask I id q else 0 := by
  unfold mask OwfCommit.GroupedRepair.select
  rw [Matrix.diagonal_mul_diagonal]
  split
  · rename_i he
    congr 1
    funext i
    by_cases e : readLabel I i = q <;> simp [label, e, he]
  · rename_i he
    rw [← Matrix.diagonal_zero]
    congr 1
    funext i
    by_cases e : readLabel I i = q <;> simp [label, e, he]

private theorem mask_fine (f : Option X → Z) (z : Z) :
    Rel L J K id (mask J f z) (mask K f z) := by
  intro M N h b B q
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ _ M,
    Matrix.mul_assoc _ (mask K id q), Matrix.mul_assoc _ (mask J id q),
    refine_mask, refine_mask]
  split
  · exact h b B q
  · simp
private theorem fine_damage (h : Factors L J K) (f : Option X → Z) (z : Z) :
    Rel L J K id (damage (forward J) (label J f) z).op
      (damage (forward K) (label K f) z).op := by
  have decider : (fun a b : Z => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Z) :=
    Subsingleton.elim _ _
  unfold damage pull
  dsimp only
  rw [decider, show (forward J : Operator (localDim J))ᴴ = (forward J : Operator (localDim J))
    from TrialWireUnitary.unitary_adjoint J, show (forward K : Operator (localDim K))ᴴ =
      (forward K : Operator (localDim K)) from TrialWireUnitary.unitary_adjoint K]
  exact (h.rotation.mul (mask_fine f z)).mul h.rotation

end

variable [Fintype Z]

theorem Factors.local_pull_mixed (trial : Factors L J K) (est : Factors L E E')
    (read f : Option X → Z) (p : Y → Bool) (n : ℕ) (A : Bool → Operator d) :
    localPull K (label K read) (slotRepair K E' f p n) (fun y => up L (A y)) =
      up L (localPull J (label J read) (slotRepair J E f p n) A) := by
  rw [OwfCommit.TrialSubspace.Bank.pull_split, OwfCommit.TrialSubspace.Bank.pull_split, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  have q := fine_damage trial read z
  have v := fine_damage trial f z
  exact ((q.mul (est.repaired p _ _ v n A)).mul q).compress trial

theorem Factors.local_exact_mixed {D k t : ℕ} (trial : Factors L J K) (est : Factors L E E')
    (read f : Option X → Z) (p : Y → Bool) (n : ℕ) (e : Fin d ↪ Fin D)
    (P : Plan Bool D k)
    (ok : LocalExact J (label J read) (slotRepair J E f p n) e P t)
    (A : Bool → Operator D) :
    up L ((eval P t [] A).submatrix e e) =
      localPull K (label K read) (slotRepair K E' f p n)
        (fun y => up L ((A y).submatrix e e)) := by
  rw [ok, trial.local_pull_mixed est read f p n (fun y => (A y).submatrix e e)]

variable {indices fingerprints D k t : ℕ} {α : Type}
local notation "Z" => SourceStopExecution.Recorder.Record indices fingerprints

theorem Factors.piece_mixed (trial : Factors L J K) (est : Factors L E E')
    (read f : Option X → Z) (p : Y → Bool) (n : ℕ) (target : Fin indices → Bool)
    (g : Option X → Option α) (test : Option α → Bool) (B : Operator d) (z : Z) :
    CandidateCheck.piece K (label K read) (slotRepair K E' f p n) target (label K g) test (up L B) z =
      up L (CandidateCheck.piece J (label J read) (slotRepair J E f p n) target (label J g) test B z) := by
  cases z with
  | none => exact (map_zero (up L)).symm
  | some z =>
    obtain ⟨i,j⟩ := z
    simp only [CandidateCheck.piece]
    split
    · rw [OwfCommit.TrialSubspace.Bank.joint_score, OwfCommit.TrialSubspace.Bank.joint_score]
      exact (trial.damage_rel (f := fun x => decide (read x = some (i,j)) && test (g x))
        true).compress trial
    · rw [OwfCommit.TrialSubspace.Bank.split_one, OwfCommit.TrialSubspace.Bank.split_one]
      have q := fine_damage trial read (some (i,j))
      have v := fine_damage trial f (some (i,j))
      have h := est.repaired p _ _ v n (fun b => if b then B else 0)
      have l (b : Bool) : up L (if b then B else 0) = if b then up L B else 0 := by
        cases b <;> simp
      simp only [l] at h
      exact ((q.mul h).mul q).compress trial

theorem Factors.first_exact_mixed (trial : Factors L J K) (est : Factors L E E')
    (read f : Option X → Z) (p : Y → Bool) (n : ℕ) (target : Fin indices → Bool)
    (g : Option X → Option α) (encode : Operator D →ₗ[ℂ] Operator d)
    (P : Plan (Bool × Option α) D k)
    (ok : FirstExact J (label J read) (slotRepair J E f p n) target (label J g) encode P t) :
    FirstExact K (label K read) (slotRepair K E' f p n) target (label K g)
      ((up L).comp encode) P t := by
  intro test h B
  rw [LinearMap.comp_apply, ok test h, LinearMap.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact (trial.piece_mixed est read f p n target g test (encode B) z).symm

end
end OwfCommit.TrialSubspace.Bank
