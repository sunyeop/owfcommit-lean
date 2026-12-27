import OwfCommit.Recording.TrialSubspace.Cross
import OwfCommit.Recording.TrialSubspace.Slot

/-! The repaired local operation factors through the sender algebra even
though the spectator slots need not be blank at entry. -/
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

open private OwfCommit.TrialSubspace.unit_pull OwfCommit.TrialSubspace.live_pull
  from OwfCommit.Recording.TrialSubspace.Equivalent

variable {L : Layout d w} {J : Instrument X d} {K : Instrument X L.dim} {f : Option X → Z}
    {E : Instrument Y d} {E' : Instrument Y L.dim}

private theorem pull_data (J : Instrument X d) (E : Instrument Y d) (A : Y → Operator d) :
    ipull (instrument (localLayout J) E) (fun y => data J (A y)) = data J (ipull E A) := by
  let L := localLayout J
  change (∑ y, ∑ i, (L.extend L (E.kraus y i))ᴴ * L.extend L (A y) *
    L.extend L (E.kraus y i)) = L.extend L (∑ y, ∑ i, (E.kraus y i)ᴴ * A y * E.kraus y i)
  simp only [Layout.extend_sum, Layout.extend_mul L L L, Layout.extend_adj]

abbrev active (J : Instrument X d) (E : Instrument Y d) :=
  instrument (localLayout J) E

theorem Factors.exit_cross (h : Factors L E E') (p : Y → Bool) (A : Operator d) :
    Cross L J K f (active J E) (active K E') p
      (exitEffect (active J E) (data J A))
      (exitEffect (active K E') (data K (up L A))) := by
  intro b c
  rw [part_exit, part_exit]
  let R := fun y : Y => if p y = b ∧ p y = c then A else 0
  have aux (J : Instrument X d) (A : Operator d) (y : Y) :
      (if p y = b ∧ p y = c then data J A else 0) =
        data J (if p y = b ∧ p y = c then A else 0) := by
    change (if _ then up (localLayout J) A else 0) = up (localLayout J) _
    split <;> simp
  have aux' (y : Y) :
      (if p y = b ∧ p y = c then data K (up L A) else 0) = data K (up L (R y)) := by
    change (if _ then up (localLayout K) (up L A) else 0) = up (localLayout K) (up L (R y))
    unfold R
    split <;> simp
  simp only [aux J, aux', active, pull_data, h _]
  exact rel_data _

theorem Factors.one_cross (h : Factors L E E') (p : Y → Bool) :
    Cross L J K f (active J E) (active K E') p 1 1 := by
  simpa only [up_one, data_one, exit_one] using
    (h.exit_cross (J := J) (K := K) (f := f) p 1)

theorem Factors.repaired (h : Factors L E E') (p : Y → Bool)
    (P : Projection (localDim J)) (Q : Projection (localDim K)) (q : Rel L J K f P.op Q.op)
    (n : ℕ) (A : Bool → Operator d) :
    Rel L J K f
      (ipull (repair (active J E) P p n) (fun b => data J (A b)))
      (ipull (repair (active K E') Q p n) (fun b => data K (up L (A b)))) := by
  unfold repair
  rw [OwfCommit.TrialSubspace.live_pull, OwfCommit.TrialSubspace.live_pull]
  change Rel L J K f
    (ipull (unitRepair (active J E) P p n) (fun _ => data J (A true)))
    (ipull (unitRepair (active K E') Q p n) (fun _ => data K (up L (A true))))
  rw [OwfCommit.TrialSubspace.unit_pull, OwfCommit.TrialSubspace.unit_pull]
  exact (cross_restore (h.one_cross p) q (h.exit_cross p (A true)) n).input

variable [Fintype Z]

private theorem pull_split (J : Instrument X d) (f : Option X → Z)
    (R : Z → Instrument Bool (localDim J)) (A : Bool → Operator d) :
    localPull J (label J f) R A =
      ∑ z, compress J
        ((damage (forward J) (label J f) z).op *
          ipull (R z) (fun b => data J (A b)) *
          (damage (forward J) (label J f) z).op) := by
  have same (z : Z) :
      GroupedRepair.projector (forward J) (label J f) z = (damage (forward J) (label J f) z).op := by
    have decider : (fun a b : Z => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Z) :=
      Subsingleton.elim _ _
    unfold damage pull
    dsimp only
    rw [decider]
    rfl
  unfold localPull compress
  have sub (S : Z → Operator (localDim J)) :
      (∑ z, S z).submatrix (blank J) (blank J) =
        ∑ z, (S z).submatrix (blank J) (blank J) := by
    ext i j : 1
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  rw [sub]
  simp only [same, ipull, data, extend, localLayout, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Projection.adjoint, Matrix.mul_assoc]

def slotRepair (J : Instrument X d) (E : Instrument Y d) (f : Option X → Z)
    (p : Y → Bool) (n : ℕ) (z : Z) :=
  repair (active J E) (damage (forward J) (label J f) z) p n

theorem Factors.local_pull (trial : Factors L J K) (est : Factors L E E')
    (f : Option X → Z) (p : Y → Bool) (n : ℕ) (A : Bool → Operator d) :
    localPull K (label K f) (slotRepair K E' f p n) (fun y => up L (A y)) =
      up L (localPull J (label J f) (slotRepair J E f p n) A) := by
  rw [pull_split, pull_split, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  have q := trial.damage_rel (f := f) z
  exact ((q.mul (est.repaired p _ _ q n A)).mul q).compress trial

theorem Factors.local_exact {D k t : ℕ} (trial : Factors L J K) (est : Factors L E E')
    (f : Option X → Z) (p : Y → Bool) (n : ℕ) (e : Fin d ↪ Fin D)
    (P : Plan Bool D k)
    (ok : LocalExact J (label J f) (slotRepair J E f p n) e P t)
    (A : Bool → Operator D) :
    up L ((eval P t [] A).submatrix e e) =
      localPull K (label K f) (slotRepair K E' f p n)
        (fun y => up L ((A y).submatrix e e)) := by
  rw [ok, trial.local_pull est f p n (fun y => (A y).submatrix e e)]

end
end OwfCommit.TrialSubspace.Bank
