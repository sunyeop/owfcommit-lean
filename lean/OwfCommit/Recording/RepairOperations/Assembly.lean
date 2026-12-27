import OwfCommit.Recording.RepairOperations.Plan
import OwfCommit.Recording.RepairOperations.Bank

/-! Typed assembly of the stopping position, tape and local source programs. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction MeasuredProgramPlan ResponseSamplerLocal
open SourceStopExecution SourceStopExecution.Recorder RetainedWorkspace
open InstrumentComposition
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [Fintype X] [Fintype Y] {d D k W r used t : ℕ}
  {J : Instrument X d} {e : Fin d ↪ Fin D}

def Draw [Nonempty Y] (e : Fin d ↪ Fin D) (P : Plan Y D k) (t : ℕ) : Prop :=
  Exact e P t (sample (PMF.uniformOfFintype Y) d)

theorem restrict_draw [Nonempty Y] {P : Plan Y D k} (ok : Draw e P t)
    {E : Y → Operator (dim J W r)} {F : Y → Operator D}
    (h : ∀ a, Restricts J W r used (E a) ((F a).submatrix e e)) :
    Restricts J W r used
      (∑ a, ((PMF.uniformOfFintype Y) a).toReal • E a) ((eval P t [] F).submatrix e e) := by
  rw [ok F, ipull_sample]
  exact restrict_sum (fun y => (h y).smul _)

variable {padded estimates seeds T : ℕ}

structure Script (T padded estimates seeds D k : ℕ) where
  steps : Steps padded estimates seeds D k
  stop : Plan (Fin T) D k
  stopTime : ℕ
  tape : Plan (Fin T → Fin padded) D k
  tapeTime : ℕ

variable (A : Script T padded estimates seeds D k)

def Script.plan : Plan Bool D k :=
  bind A.stop A.stopTime fun j => bind A.tape A.tapeTime fun tape =>
    A.steps.run true T tape j

def Script.time := A.stopTime + (A.tapeTime + A.steps.time T)

theorem Script.bounded (steps : A.steps.Bounds) (stop : Bounded A.stop A.stopTime)
    (tape : Bounded A.tape A.tapeTime) : Bounded A.plan A.time :=
  bounded_bind _ _ _ stop fun j => bounded_bind _ _ _ tape fun tape =>
    A.steps.bounded_run steps true T tape j

end
end OwfCommit.RepairOperation
