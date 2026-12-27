import OwfCommit.Recording.TrialSubspace.Bank
import OwfCommit.Recording.TrialSubspace.Transport
import OwfCommit.Recording.RootCircuit.Read

/-! An implementation may use a different set of Kraus labels for the
trial. Equality of the labeled channels transports the repaired record
while keeping both the measured label and the returned sender state. -/
namespace OwfCommit.SourceCircuit

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation TrialSubspace
open TrialSubspace.Bank RootCircuitRead
open HeavyWorkspaceSender (Layout)
open UniformEstimateRepair
open TrialDilation (forward init)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TrialSubspace.unit_pull from OwfCommit.Recording.TrialSubspace.Equivalent

variable {d D w k t : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    {L : Layout d w} {J : Instrument X d} {K : Instrument X L.dim}
    {E : Instrument Y d} {E' : Instrument Y L.dim} {f : Option X → Z}

def trivial (d : ℕ) : Layout d 1 where
  dim := d
  coordinates := ⟨fun i => (i,0), Prod.fst,fun _ => rfl,fun x => by
    exact Prod.ext rfl (Subsingleton.elim _ _)⟩

theorem up_trivial (M : Operator d) : up (trivial d) M = M := by
  ext i j : 1
  exact ((trivial d).extend_entry (trivial d) M i j 0 0).trans (ite_eq_left rfl)

theorem lift_same {I I' : Instrument X d} (h : Same I I') : Factors (trivial d) I I' := by
  intro B
  simp only [up_trivial]
  exact (h B).symm

omit [Fintype Z] in
theorem units (h : Factors L E E') (p : Y → Bool)
    (P : HeavySourceEstimate.Projection (localDim J))
    (Q : HeavySourceEstimate.Projection (localDim K)) (q : Rel L J K f P.op Q.op)
    (n : ℕ) (A : Operator d) :
    Rel L J K f
      (ipull (unitRepair (active J E) P p n) (fun _ => data J A))
      (ipull (unitRepair (active K E') Q p n) (fun _ => data K (up L A))) := by
  rw [OwfCommit.TrialSubspace.unit_pull, OwfCommit.TrialSubspace.unit_pull]
  exact (cross_restore (h.one_cross p) q (h.exit_cross p A) n).input

def result (J : Instrument X d) (f : Option X → Z)
    (R : Z → Instrument Unit (localDim J)) (A : Z → Operator d) :=
  compress J (∑ z, ∑ j,
    let U : Operator (localDim J) := (R z).kraus () j * GroupedRepair.projector (forward J) (label J f) z
    Uᴴ * (data J (A z)) * U)

theorem split_result (J : Instrument X d) (f : Option X → Z)
    (R : Z → Instrument Unit (localDim J)) (A : Z → Operator d) :
    result J f R A =
      ∑ z, compress J
        ((damage (forward J) (label J f) z).op *
          ipull (R z) (fun _ => data J (A z)) *
          (damage (forward J) (label J f) z).op) := by
  have same (z : Z) :
      GroupedRepair.projector (forward J) (label J f) z = (damage (forward J) (label J f) z).op := by
    have decider : (fun a b : Z => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Z) :=
      Subsingleton.elim _ _
    unfold damage UniformEstimateRepair.pull
    dsimp only
    rw [decider]
    rfl
  unfold result compress
  have sub (S : Z → Operator (localDim J)) :
      (∑ z, S z).submatrix (blank J) (blank J) =
        ∑ z, (S z).submatrix (blank J) (blank J) := by
    ext i j : 1
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  rw [sub]
  simp only [same,ipull,Fintype.sum_unique,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.conjTranspose_mul,HeavySourceEstimate.Projection.adjoint,Matrix.mul_assoc]

def unitSlot (J : Instrument X d) (E : Instrument Y d) (f : Option X → Z)
    (p : Y → Bool) (n : ℕ) (z : Z) :=
  unitRepair (active J E) (damage (forward J) (label J f) z) p n

theorem factor_result (trial : Factors L J K) (est : Factors L E E')
    (f : Option X → Z) (p : Y → Bool) (n : ℕ) (A : Z → Operator d) :
    result K f (unitSlot K E' f p n) (fun z => up L (A z)) =
      up L (result J f (unitSlot J E f p n) A) := by
  rw [split_result,split_result,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  have q := trial.damage_rel (f := f) z
  exact ((q.mul (units est p _ _ q n (A z))).mul q).compress trial

theorem transfer {A : Type} [Fintype A] {I I' : Instrument (Option A) d}
    {est : Unit → Instrument Y d} {value : Y → ℝ} {tol : ℝ} {fuel : ℕ} {y : Y}
    {e : Fin d ↪ Fin D} {P : Run (Option A) D k t}
    (same : Same I I') (ok : RecordMatch I est value tol fuel y e P) :
    RecordMatch I' est value tol fuel y e P := by
  intro B
  rw [ok B]
  have h := factor_result (lift_same same)
    (lift_same (I := est ()) (I' := est ()) (fun _ => rfl))
    (id ∘ Option.join) (fun z => decide (|value z - value y| ≤ tol)) fuel
    (fun z => (B z).submatrix e e)
  simp only [up_trivial] at h
  exact h.symm

end
end OwfCommit.SourceCircuit
