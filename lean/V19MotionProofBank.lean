import V19MotionProofFrames

/-! Restriction to a retained bank with a blank prefix. The condition is
entrywise on the entire fresh subspace, including off-diagonal entries. -/
namespace OwfCommit.V19MotionProof

open Matrix ClassicalInteraction V19HeavyHistoryWorkspace V19RetainedWorkspace
open V19HeavySlotRotation V19HeavyWorkspaceSender
open scoped Classical Kronecker
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19HeavyHistoryWorkspace.onData_eq
  OwfCommit.V19HeavyHistoryWorkspace.dataOrder OwfCommit.V19HeavyHistoryWorkspace.onData_one
  OwfCommit.V19HeavyHistoryWorkspace.onData_mul OwfCommit.V19HeavyHistoryWorkspace.onData_adj
  from V19HeavyHistoryWorkspace
open private OwfCommit.V19RetainedWorkspace.onSlot_adj
  OwfCommit.V19RetainedWorkspace.onSlot_mul from V19RetainedWorkspace
open private OwfCommit.V19UniformEstimateActive.data_onSlot from V19UniformEstimateActive

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ)
local notation "N" => dim J W r

theorem data_entry (A : Operator d) (p q : Register J W r) :
    onData J W r A (pack J W r p) (pack J W r q) =
      if p.2 = q.2 then A p.1 q.1 else 0 := by
  rw [OwfCommit.V19HeavyHistoryWorkspace.onData_eq]
  simp only [OwfCommit.V19HeavyHistoryWorkspace.dataOrder, Matrix.submatrix_apply, pack,
    Equiv.trans_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq,
    mul_ite, mul_one, mul_zero]

variable {J W r}
variable {used v : ℕ} {M : Operator (dim J W r)} {A : Operator d}

theorem Restricts.entry (h : Restricts J W r used M A)
    (p q : Register J W r) (hp : Fresh J W r used p.2) (hq : Fresh J W r used q.2) :
    M (pack J W r p) (pack J W r q) =
      onData J W r A (pack J W r p) (pack J W r q) := by
  rw [data_entry]
  exact h _ _ hp hq _ _

theorem Restricts.mono (h : Restricts J W r v M A) (le : used ≤ v) :
    Restricts J W r used M A := by
  intro s t hs ht
  exact h s t (fun j hj => hs j (lt_of_le_of_lt (Nat.add_le_add_left le j.val) hj)) (fun j hj => ht j (lt_of_le_of_lt (Nat.add_le_add_left le j.val) hj))

theorem restrict_data (A : Operator d) : Restricts J W r used (onData J W r A) A :=
  fun s t _ _ i j => data_entry J W r A (i,s) (j,t)

theorem restrict_one : Restricts J W r used 1 1 := by
  simpa only [OwfCommit.V19HeavyHistoryWorkspace.onData_one] using
    (restrict_data (J := J) (W := W) (r := r) (used := used) 1)

theorem restrict_zero : Restricts J W r used 0 0 := by
  simpa only [map_zero] using (restrict_data (J := J) (W := W) (r := r) (used := used) 0)

theorem Restricts.smul (h : Restricts J W r used M A) (a : ℝ) :
    Restricts J W r used (a • M) (a • A) := by
  intro s t hs ht i j
  rw [Matrix.smul_apply, h s t hs ht]
  split <;> simp only [Matrix.smul_apply,smul_zero]

theorem restrict_sum {α : Type} [Fintype α] {U : α → Operator (dim J W r)} {B : α → Operator d}
    (h : ∀ a, Restricts J W r used (U a) (B a)) : Restricts J W r used (∑ a, U a) (∑ a, B a) := by
  intro s t hs ht i j
  simp only [Matrix.sum_apply,fun a => h a s t hs ht i j]
  by_cases eq : s = t <;> simp only [eq, ite_true, ite_false,Finset.sum_const_zero]


end
end OwfCommit.V19MotionProof
