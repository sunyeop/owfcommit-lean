import OwfCommit.Recording.TrialSubspace.Bank
import OwfCommit.Extraction.CandidateCheck.Local

/-! Transport the fresh-slot checks through an arbitrary retained spectator
bank. A hit is a single joint diagonal projection on the trial label. -/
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

variable {d w : ℕ} {X Y α : Type} [Fintype X] [Fintype Y]


open CandidateCheck (score piece FirstExact LastExact)
open private OwfCommit.GroupedRepair.select_star from OwfCommit.Recording.GroupedRepair

variable {L : Layout d w} {J : Instrument X d} {K : Instrument X L.dim}
    {E : Instrument Y d} {E' : Instrument Y L.dim}
    {indices fingerprints D k t : ℕ}
local notation "Z" => SourceStopExecution.Recorder.Record indices fingerprints

private theorem full_score (J : Instrument X d) (g : Option X → Option α)
    (test : Option α → Bool) :
    (forward J : Operator (localDim J))ᴴ * score test (label J g) *
      (forward J : Operator (localDim J)) =
    (damage (forward J) (label J (test ∘ g)) true).op := by
  unfold damage pull
  dsimp only
  have e : (fun a b : Bool => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Bool) :=
    Subsingleton.elim _ _
  rw [e]
  rfl

theorem Factors.last_exact (trial : Factors L J K) (g : Option X → Option α)
    (encode : Operator D →ₗ[ℂ] Operator d) (P : Plan (Option α) D k)
    (ok : LastExact J (label J g) encode P t) :
    LastExact K (label K g) ((up L).comp encode) P t := by
  intro test h
  rw [LinearMap.comp_apply, ok test h, full_score, full_score]
  exact ((trial.damage_rel (f := test ∘ g) true).compress trial).symm

private theorem joint_score (J : Instrument X d) (f : Option X → Z)
    (g : Option X → Option α) (test : Option α → Bool) (z : Z) :
    let V := OwfCommit.GroupedRepair.select (label J f) z * (forward J : Operator (localDim J))
    Vᴴ * score test (label J g) * V =
    (damage (forward J) (label J (fun x => decide (f x = z) && test (g x))) true).op := by
  let S := OwfCommit.GroupedRepair.select (label J f) z
  let b := fun x => decide (f x = z) && test (g x)
  have h : S * score test (label J g) * S = mask J b true := by
    unfold S mask score OwfCommit.GroupedRepair.select
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases e : f (readLabel J i) = z <;> simp [b, label, e]
  have e : (fun a b : Bool => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Bool) :=
    Subsingleton.elim _ _
  unfold damage pull
  dsimp only
  rw [e, Matrix.conjTranspose_mul, OwfCommit.GroupedRepair.select_star]
  have l := congrArg (fun M : Operator (localDim J) =>
    (forward J : Operator (localDim J))ᴴ * M * (forward J : Operator (localDim J))) h
  simp only [Matrix.mul_assoc] at l ⊢
  exact l

private theorem split_one (J : Instrument X d) (f : Option X → Z)
    (R : Instrument Bool (localDim J)) (B : Operator d) (z : Z) :
    (∑ b, ∑ j,
        let A := R.kraus b j * GroupedRepair.projector (forward J) (label J f) z
        compress J (Aᴴ * (show Operator (localDim J) from
          (localLayout J).extend (localLayout J) (if b then B else 0)) * A)) =
      compress J ((damage (forward J) (label J f) z).op *
        ipull R (fun b => data J (if b then B else 0)) *
        (damage (forward J) (label J f) z).op) := by
  have same : GroupedRepair.projector (forward J) (label J f) z =
      (damage (forward J) (label J f) z).op := by
    have decider : (fun a b : Z => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Z) :=
      Subsingleton.elim _ _
    unfold damage pull
    dsimp only
    rw [decider]
    rfl
  ext i j : 1
  simp only [same, ipull, data, extend, localLayout, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Projection.adjoint, Matrix.mul_assoc, compress,
    Matrix.submatrix_apply, Matrix.sum_apply]

theorem Factors.piece (trial : Factors L J K) (est : Factors L E E')
    (f : Option X → Z) (p : Y → Bool) (n : ℕ) (target : Fin indices → Bool)
    (g : Option X → Option α) (test : Option α → Bool) (B : Operator d) (z : Z) :
    piece K (label K f) (slotRepair K E' f p n) target (label K g) test (up L B) z =
      up L (piece J (label J f) (slotRepair J E f p n) target (label J g) test B z) := by
  cases z with
  | none => exact (map_zero (up L)).symm
  | some z =>
    obtain ⟨i,j⟩ := z
    simp only [CandidateCheck.piece]
    split
    · rw [joint_score, joint_score]
      exact (trial.damage_rel (f := fun x => decide (f x = some (i,j)) && test (g x))
        true).compress trial
    · rw [split_one, split_one]
      have q := trial.damage_rel (f := f) (some (i,j))
      have h := est.repaired p _ _ q n (fun b => if b then B else 0)
      have l (b : Bool) : up L (if b then B else 0) = if b then up L B else 0 := by
        cases b <;> simp
      simp only [l] at h
      exact ((q.mul h).mul q).compress trial

theorem Factors.first_exact (trial : Factors L J K) (est : Factors L E E')
    (f : Option X → Z) (p : Y → Bool) (n : ℕ) (target : Fin indices → Bool)
    (g : Option X → Option α) (encode : Operator D →ₗ[ℂ] Operator d)
    (P : Plan (Bool × Option α) D k)
    (ok : FirstExact J (label J f) (slotRepair J E f p n) target (label J g) encode P t) :
    FirstExact K (label K f) (slotRepair K E' f p n) target (label K g)
      ((up L).comp encode) P t := by
  intro test h B
  rw [LinearMap.comp_apply, ok test h, LinearMap.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact (trial.piece est f p n target g test (encode B) z).symm

end
end OwfCommit.TrialSubspace.Bank
