import OwfCommit.Recording.RepairOperations.Local

/-! Restriction to a retained bank with a blank prefix. The condition is
entrywise on the entire fresh subspace, including off-diagonal entries. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction HeavyHistoryWorkspace RetainedWorkspace
open HeavySlotRotation HeavyWorkspaceSender
open scoped Classical Kronecker
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ)
abbrev Stores := (Fin W → Work J) × Fin r
abbrev pack := Fintype.equivFin (Register J W r)
local notation "N" => dim J W r

def Fresh (used : ℕ) (s : Stores J W r) : Prop :=
  ∀ j : Fin W, j.val + used < W → s.1 j = InstrumentDilation.blank J

def Restricts (used : ℕ) (M : Operator N) (A : Operator d) : Prop :=
  ∀ s t : Stores J W r, Fresh J W r used s → Fresh J W r used t → ∀ i j : Fin d,
    M (pack J W r (i,s)) (pack J W r (j,t)) = if s = t then A i j else 0


end
end OwfCommit.RepairOperation
