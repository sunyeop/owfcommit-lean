import OwfCommit.Recording.RepairOperations.Bank

/-! Restriction to a retained bank with a blank prefix. The condition is
entrywise on the entire fresh subspace, including off-diagonal entries. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction HeavyHistoryWorkspace RetainedWorkspace
open HeavySlotRotation HeavyWorkspaceSender
open scoped Classical Kronecker
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.HeavyHistoryWorkspace.onData_mul OwfCommit.HeavyHistoryWorkspace.onData_adj
  from OwfCommit.Recording.HeavySources.HistoryWorkspace
open private OwfCommit.RetainedWorkspace.onSlot_adj
  OwfCommit.RetainedWorkspace.onSlot_mul from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.UniformEstimateActive.data_onSlot from OwfCommit.Recording.Estimates.UniformEstimateActive

variable {X : Type} [Fintype X] {d : ℕ} {J : Instrument X d} {W r : ℕ}
local notation "N" => dim J W r
variable {used v : ℕ} {M : Operator (dim J W r)} {A : Operator d}
private theorem restrict_conj (h : Restricts J W r v M A) (K : Operator (dim J W r))
    (copy : ∀ p q : Register J W r, Fresh J W r used q.2 →
      K (pack J W r p) (pack J W r q) ≠ 0 → Fresh J W r v p.2)
    {B : Operator d} (result : Restricts J W r used (Kᴴ * onData J W r A * K) B) :
    Restricts J W r used (Kᴴ * M * K) B := by
  intro s t hs ht i j
  rw [← result s t hs ht i j, Matrix.mul_apply, Matrix.mul_apply,
    ← (pack J W r).sum_comp, ← (pack J W r).sum_comp
      (fun x => (Kᴴ * onData J W r A) (pack J W r (i,s)) x * K x (pack J W r (j,t)))]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : K (pack J W r q) (pack J W r (j,t)) = 0
  · simp [hq]
  apply congrArg (· * K (pack J W r q) (pack J W r (j,t)))
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (pack J W r).sum_comp, ← (pack J W r).sum_comp
    (fun x => Kᴴ (pack J W r (i,s)) x * onData J W r A x (pack J W r q))]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : K (pack J W r p) (pack J W r (i,s)) = 0
  · simp [hp]
  rw [h.entry p q (copy p (i,s) hs hp) (copy q (j,t) ht hq)]

theorem Restricts.data (h : Restricts J W r used M A) (K : Operator d) :
    Restricts J W r used ((onData J W r K)ᴴ * M * onData J W r K) (Kᴴ * A * K) := by
  apply restrict_conj h
  · intro p q hq nz j hj
    have eq : p.2.1 j = q.2.1 j := by
      by_contra ne
      exact nz (onData_carries J W r j K p q ne)
    rw [eq, hq j hj]
  · rw [← OwfCommit.HeavyHistoryWorkspace.onData_adj,
      ← OwfCommit.HeavyHistoryWorkspace.onData_mul, ← OwfCommit.HeavyHistoryWorkspace.onData_mul]
    exact restrict_data _

theorem restrict_estimate {Y : Type} [Fintype Y] (I : Instrument Y d)
    {E : Y → Operator (dim J W r)} {F : Y → Operator d}
    (h : ∀ y, Restricts J W r used (E y) (F y)) :
    Restricts J W r used (ipull (liftEstimate J W r I) E) (ipull I F) :=
  restrict_sum fun y => restrict_sum fun k => (h y).data (I.kraus y k)

variable [NeZero W]

omit [NeZero W] in
private theorem shift_data (A : Operator d) :
    (advanceGate J W r : Operator (dim J W r))ᴴ * onData J W r A * (advanceGate J W r : Operator (dim J W r)) =
      onData J W r A := by
  let U : Operator (dim J W r) := advanceGate J W r
  have fwd : U * onData J W r A * Uᴴ = onData J W r A := by
    rw [show U = (rearrangeGate J W r (finRotate W) : Operator (dim J W r)) from rfl, rearrangeGate_conj]
    ext a b : 1
    obtain ⟨p, rfl⟩ := (pack J W r).surjective a
    obtain ⟨q, rfl⟩ := (pack J W r).surjective b
    rw [rearrange_entry, data_entry, data_entry]
    let σ := (finRotate W).symm
    have eq : (basis J W r σ p).2 = (basis J W r σ q).2 ↔ p.2 = q.2 := by
      change (p.2.1 ∘ σ,p.2.2) = (q.2.1 ∘ σ,q.2.2) ↔ _
      constructor
      · intro hx
        have hx₂ := congrArg Prod.snd hx
        refine Prod.ext ?_ hx₂
        funext j
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
          congrFun (congrArg Prod.fst hx) (σ.symm j)
      · intro hx
        rw [hx]
    unfold σ at eq
    simp only [eq]
    rfl
  have inv : Uᴴ * U = 1 := Unitary.coe_star_mul_self (advanceGate J W r)
  change Uᴴ * onData J W r A * U = _
  calc
    _ = Uᴴ * (U * onData J W r A * Uᴴ) * U := by rw [fwd]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inv, Matrix.one_mul,
      Matrix.mul_assoc, inv, Matrix.mul_one]

private theorem blank_slot (fits : used < W) (B : Operator (localDim J)) :
    Restricts J W r used (onSlot J W r 0 B) (compress J B) := by
  intro s t hs ht i j
  have h₀ : (0 : Fin W).val + used < W := by simpa using fits
  have hs₀ := hs 0 h₀
  have ht₀ := ht 0 h₀
  have same : (split J W r 0 (i,s)).2 = (split J W r 0 (j,t)).2 ↔ s = t := by
    constructor
    · intro h
      apply Prod.ext
      · funext a
        by_cases ha : a = 0
        · rw [ha,hs₀,ht₀]
        · exact congrArg (fun x : Spectator J W r 0 => x.1 ⟨a,ha⟩) h
      · have h₂ := congrArg Prod.snd h
        exact h₂
    · rintro rfl; rfl
  rw [onSlot_entry]
  simp only [same]
  change (if s = t then B (finProdFinEquiv (i,s.1 0)) (finProdFinEquiv (j,t.1 0)) else 0) = _
  rw [hs₀,ht₀]
  rfl

theorem Restricts.slot (h : Restricts J W r (used+1) M A) (fits : used < W)
    (K : Operator (localDim J)) :
    let U : Operator (dim J W r) := (advanceGate J W r : Operator (dim J W r)) * onSlot J W r 0 K
    Restricts J W r used (Uᴴ * M * U)
      (compress J (Kᴴ * (show Operator (localDim J) from (localLayout J).extend (localLayout J) A) * K)) := by
  dsimp only
  apply restrict_conj h
  · intro p q hq nz j hj
    let i : Fin W := ⟨j.val+1,by omega⟩
    have hi : i ≠ 0 := by simp [i]
    have hc := carries_mul J W r (advanceGate_carries J W r i j rfl)
      (onSlot_carries J W r (active := 0) hi K)
    have eq : p.2.1 j = q.2.1 i := by
      by_contra ne
      exact nz (hc p q ne)
    rw [eq,hq i (by simp only [i]; omega)]
  · let U : Operator (dim J W r) := advanceGate J W r
    let L := onSlot J W r 0 K
    have assoc : (U * L)ᴴ * onData J W r A * (U * L) =
        Lᴴ * (Uᴴ * onData J W r A * U) * L := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [assoc,show Uᴴ * onData J W r A * U = onData J W r A from shift_data A]
    rw [← OwfCommit.UniformEstimateActive.data_onSlot J W r 0 A]
    unfold L
    rw [← OwfCommit.RetainedWorkspace.onSlot_adj, ← OwfCommit.RetainedWorkspace.onSlot_mul,
      ← OwfCommit.RetainedWorkspace.onSlot_mul]
    exact blank_slot fits _

end
end OwfCommit.RepairOperation
