import OwfCommit.Extraction.CandidateCheck.Local
import OwfCommit.Recording.RepairOperations.Slot
import OwfCommit.Extraction.CHV.SharedTerminal
import OwfCommit.Recording.ResponseSampler.Link

/-! A measured terminal is a diagonal test on the front slot. -/

namespace OwfCommit.CandidateCheck
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
open HeavyHistoryWorkspace RetainedWorkspace HeavyWorkspaceSender
open SourceStopExecution SourceStopExecution.Recorder CHVSharedTerminal
open HeavyParentInstrument EffectBound
open ResponseSamplerEmbed (pull_constant pull_route)
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair
open private OwfCommit.RetainedWorkspace.onSlot_mul
  OwfCommit.RetainedWorkspace.onSlot_adj from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.RepairOperation.blank_slot from OwfCommit.Recording.RepairOperations.Shift
open private OwfCommit.RepairOperation.select_slot OwfCommit.RepairOperation.project from OwfCommit.Recording.RepairOperations.Slot

theorem diagonal_pull {α : Type} {d : ℕ} (test : Option α → Bool)
    (answer : Fin d → Option α) :
    ipull (Quantum.measure id) (fun w : Fin d => if test (answer w) then 1 else 0) =
      score test answer := by
  rw [ipull_measure]
  ext i j : 1
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases eq : i = j
    · subst j
      cases h : test (answer i) <;>
        simp [score,OwfCommit.GroupedRepair.select,h,Matrix.mul_apply,Matrix.diagonal_apply]
    · cases h : test (answer i) <;>
        simp [score,OwfCommit.GroupedRepair.select,Matrix.mul_apply,Matrix.diagonal_apply,eq]
  · intro y _ ne
    cases h : test (answer y) <;>
      simp [OwfCommit.GroupedRepair.select,Matrix.mul_apply,Matrix.diagonal_apply,Ne.symm ne]
variable {X α : Type} [Fintype X] {d D k : ℕ} {J : Instrument X d} {W r : ℕ} [NeZero W]
variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  {S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image}
  {I : Instrument (Option (Fin estimates)) d}
local notation "R" => RawSource.withoutHeavy (cyclic J W r S I)
local notation "N" => dim J W r
local notation "m" => localDim J
local notation "U" => (TrialDilation.forward J : Operator m)
local notation "Y" => Record indices fingerprints

def focus (J : Instrument X d) (W r : ℕ) [NeZero W] (j : Fin (dim J W r)) : Fin (localDim J) :=
  (split J W r 0 ((pack J W r).symm j)).1

theorem score_slot (test : Option α → Bool) (answer : Fin m → Option α) :
    score test (answer ∘ focus J W r) = onSlot J W r 0 (score test answer) := by
  ext i j : 1
  obtain ⟨a,rfl⟩ := (pack J W r).surjective i
  obtain ⟨b,rfl⟩ := (pack J W r).surjective j
  rw [onSlot_entry]
  by_cases same : a = b
  · subst b
    simp [score,focus]
  · have ne := fun h => same ((pack J W r).injective h)
    by_cases spec : (split J W r 0 a).2 = (split J W r 0 b).2
    · have diff := fun h => same ((split J W r 0).injective (Prod.ext h spec))
      rw [ite_eq_left spec,score,score,Matrix.diagonal_apply_ne _ ne,Matrix.diagonal_apply_ne _ diff]
    · rw [ite_eq_right spec,score,Matrix.diagonal_apply_ne _ ne]

theorem restrict_read (test : Option α → Bool) (answer : Fin m → Option α)
    {used : ℕ} (fits : used < W) (V : Operator m) :
    Restricts J W r used
      ((onSlot J W r 0 V)ᴴ * score test (answer ∘ focus J W r) * onSlot J W r 0 V)
      (compress J (Vᴴ * score test answer * V)) := by
  rw [score_slot, ← OwfCommit.RetainedWorkspace.onSlot_adj,
    ← OwfCommit.RetainedWorkspace.onSlot_mul, ← OwfCommit.RetainedWorkspace.onSlot_mul]
  exact OwfCommit.RepairOperation.blank_slot fits _

end
end OwfCommit.CandidateCheck
