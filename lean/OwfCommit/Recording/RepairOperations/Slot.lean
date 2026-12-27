import OwfCommit.Recording.RepairOperations.Shift
import OwfCommit.Recording.RepairOperations.Pull
import OwfCommit.Extraction.RawSource

/-! One completed source cycle consumes one blank slot. The next
observable only needs to agree on the remaining fresh subspace. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction HeavyHistoryWorkspace RetainedWorkspace
open HeavySlotRotation HeavyWorkspaceSender SourceStopExecution SourceStopExecution.Recorder
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.HeavyHistoryWorkspace.activeBasis from OwfCommit.Recording.HeavySources.HistoryWorkspace
open private OwfCommit.RetainedWorkspace.onSlot_mul
  OwfCommit.RetainedWorkspace.onSlot_adj from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ) [NeZero W]
local notation "N" => dim J W r
variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image)
  (I : Instrument (Option (Fin estimates)) d)
local notation "R" => RawSource.withoutHeavy (cyclic J W r S I)
local notation "Z" => Record indices fingerprints

private theorem select_slot (read : Fin (localDim J) → Z) (z : Z) :
    onSlot J W r 0 (OwfCommit.GroupedRepair.select read z) =
      OwfCommit.GroupedRepair.select (fun j => read (split J W r 0 ((pack J W r).symm j)).1) z := by
  ext p q : 1
  obtain ⟨a,rfl⟩ := (pack J W r).surjective p
  obtain ⟨b,rfl⟩ := (pack J W r).surjective q
  rw [onSlot_entry]
  by_cases same : a = b
  · subst b
    simp [OwfCommit.GroupedRepair.select,pack]
  · have packed_ne := fun h => same ((pack J W r).injective h)
    by_cases spec : (split J W r 0 a).2 = (split J W r 0 b).2
    · have diff := fun h => same ((split J W r 0).injective (Prod.ext h spec))
      rw [ite_eq_left spec, OwfCommit.GroupedRepair.select, OwfCommit.GroupedRepair.select,
        Matrix.diagonal_apply_ne _ packed_ne, Matrix.diagonal_apply_ne _ diff]
    · rw [ite_eq_right spec, OwfCommit.GroupedRepair.select, Matrix.diagonal_apply_ne _ packed_ne]

private theorem project (c : Fin padded) (g : Fin seeds) (z : Z) :
    GroupedRepair.projector (R).lookahead ((R).read c g) z =
      onSlot J W r 0 (GroupedRepair.projector (TrialDilation.forward J) (S.read c g) z) := by
  unfold GroupedRepair.projector
  rw [OwfCommit.RetainedWorkspace.onSlot_mul, OwfCommit.RetainedWorkspace.onSlot_mul,
    OwfCommit.RetainedWorkspace.onSlot_adj, select_slot]
  rfl

private theorem compress_sum {Y : Type} [Fintype Y] (M : Y → Operator (localDim J)) :
    compress J (∑ y, M y) = ∑ y, compress J (M y) := by
  ext i j : 1
  simp only [compress, Matrix.submatrix_apply,Matrix.sum_apply]

theorem restrict_seed (c : Fin padded) (a : Fin estimates) (g : Fin seeds)
    {used : ℕ} (fits : used < W) {E : Z → Bool → Operator N} {F : Bool → Operator d}
    (h : ∀ z b, Restricts J W r (used+1) (E z b) (F b)) :
    Restricts J W r used (seedPull R c a g E)
      (localPull J (S.read c g) (S.repair a c g) F) := by
  simp only [seedPull,localPull,compress_sum]
  apply restrict_sum
  intro z
  apply restrict_sum
  intro b
  apply restrict_sum
  intro j
  let A : Operator (localDim J) := (S.repair a c g z).kraus b j
  let B : Operator (localDim J) := GroupedRepair.projector (TrialDilation.forward J) (S.read c g) z
  have eq : ((R).repair a c g z).kraus b j * GroupedRepair.projector (R).lookahead ((R).read c g) z =
      (advanceGate J W r : Operator N) * onSlot J W r 0 (A * B) := by
    rw [project, OwfCommit.RetainedWorkspace.onSlot_mul, ← Matrix.mul_assoc]
    rfl
  rw [eq]
  exact (h z b).slot fits (A * B)

end
end OwfCommit.RepairOperation
