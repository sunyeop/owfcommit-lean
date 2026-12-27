import OwfCommit.Recording.HeavySources.CoarseCycle
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A fixed trial acts at the front of a cyclic bank. A separate hidden
unitary advances the bank after the coarse trial has been reversed. -/
namespace OwfCommit.HeavySlotRotation

open Matrix ClassicalInteraction SourceRootReadout RecorderInstrument
open RetainedWorkspace
open scoped Classical
noncomputable section

open private OwfCommit.RetainedWorkspace.unitReference_inj from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.RetainedWorkspace.onSlot_adj OwfCommit.RetainedWorkspace.onSlot_mul from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ)

/-- Physical position `k` stores the workspace previously at `σ k`.
The sender and the reference registers are left in place. -/
def basis (σ : Equiv.Perm (Fin W)) : Equiv.Perm (Register J W r) where
  toFun p := (p.1, p.2.1 ∘ σ, p.2.2)
  invFun p := (p.1, p.2.1 ∘ σ.symm, p.2.2)
  left_inv := by
    rintro ⟨a,s,u⟩
    simp [Function.comp_def]
  right_inv := by
    rintro ⟨a,s,u⟩
    simp [Function.comp_def]

private abbrev pack := Fintype.equivFin (Register J W r)

/-- The basis permutation in the common finite matrix indexing. -/
def packed (σ : Equiv.Perm (Fin W)) : Equiv.Perm (Fin (dim J W r)) :=
  (pack J W r).symm.trans ((basis J W r σ).trans (pack J W r))

@[simp] theorem packed_symm_apply (σ : Equiv.Perm (Fin W)) (a : Register J W r) :
    (packed J W r σ).symm (pack J W r a) = pack J W r (basis J W r σ.symm a) := by
  change pack J W r (basis J W r σ.symm ((pack J W r).symm (pack J W r a))) = _
  rw [Equiv.symm_apply_apply]

/-- Full matrix of the same state in the rearranged workspace. -/
def rearrange (σ : Equiv.Perm (Fin W)) (ρ : Operator (dim J W r)) : Operator (dim J W r) :=
  ρ.submatrix (packed J W r σ).symm (packed J W r σ).symm

theorem rearrange_entry (σ : Equiv.Perm (Fin W)) (ρ : Operator (dim J W r))
    (a b : Register J W r) :
    rearrange J W r σ ρ (pack J W r a) (pack J W r b) =
      ρ (pack J W r (basis J W r σ.symm a)) (pack J W r (basis J W r σ.symm b)) := by
  simp only [rearrange, Matrix.submatrix_apply, packed_symm_apply]

/-- Implement the workspace relabelling with an actual permutation unitary. -/
def rearrangeGate (σ : Equiv.Perm (Fin W)) : unitaryGroup (Fin (dim J W r)) ℂ :=
  let p : Equiv.Perm (Fin (dim J W r)) := (packed J W r σ).symm
  ⟨p.permMatrix ℂ, Matrix.mem_unitaryGroup_iff'.mpr (by
    change (p.permMatrix ℂ)ᴴ * p.permMatrix ℂ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one])⟩

private theorem perm_entry {A : Type} [DecidableEq A] (σ : Equiv.Perm A) (a b : A) :
    σ.permMatrix ℂ a b = if σ a = b then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem rearrangeGate_entry (σ : Equiv.Perm (Fin W)) (a b : Register J W r) :
    (rearrangeGate J W r σ : Operator (dim J W r)) (pack J W r a) (pack J W r b) =
      if basis J W r σ.symm a = b then 1 else 0 := by
  change (Equiv.Perm.permMatrix ℂ (packed J W r σ).symm)
    (pack J W r a) (pack J W r b) = _
  simp only [perm_entry, packed_symm_apply, Equiv.apply_eq_iff_eq]

theorem rearrangeGate_conj (σ : Equiv.Perm (Fin W)) (ρ : Operator (dim J W r)) :
    (rearrangeGate J W r σ : Operator (dim J W r)) * ρ *
      (rearrangeGate J W r σ : Operator (dim J W r))ᴴ = rearrange J W r σ ρ := by
  ext a b : 1
  simp only [rearrangeGate, rearrange, Matrix.mul_apply, Matrix.conjTranspose_apply, perm_entry,
    Matrix.submatrix_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    apply_ite (star : ℂ → ℂ), star_one, star_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem rearrange_mul (σ : Equiv.Perm (Fin W)) (A B : Operator (dim J W r)) :
    rearrange J W r σ (A * B) = rearrange J W r σ A * rearrange J W r σ B :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

private theorem rearrange_adj (σ : Equiv.Perm (Fin W)) (A : Operator (dim J W r)) :
    rearrange J W r σ Aᴴ = (rearrange J W r σ A)ᴴ := by
  simp only [rearrange, Matrix.conjTranspose_submatrix]

private theorem spectators_eq (σ : Equiv.Perm (Fin W)) (i : Fin W) (a b : Register J W r) :
    (split J W r (σ i) (basis J W r σ.symm a)).2 =
      (split J W r (σ i) (basis J W r σ.symm b)).2 ↔
      (split J W r i a).2 = (split J W r i b).2 := by
  change ((fun k : {k // k ≠ σ i} => a.2.1 (σ.symm k)), a.2.2) =
      ((fun k : {k // k ≠ σ i} => b.2.1 (σ.symm k)), b.2.2) ↔
    ((fun j : {j // j ≠ i} => a.2.1 j), a.2.2) =
      ((fun j : {j // j ≠ i} => b.2.1 j), b.2.2)
  simp only [Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨h,href⟩
    refine ⟨fun j => ?_,href⟩
    simpa only [Equiv.symm_apply_apply] using h ⟨σ j, fun eq => j.property (σ.injective eq)⟩
  · rintro ⟨h,href⟩
    exact ⟨fun k => h ⟨σ.symm k, fun eq => k.property (σ.symm_apply_eq.mp eq)⟩,href⟩

/-- Every slot-local operator is transported to the corresponding physical
position, retaining spectators and all off-diagonal entries. -/
theorem onSlot_rearrange (σ : Equiv.Perm (Fin W)) (i : Fin W)
    (M : Operator (d * InstrumentDilation.workspace J)) :
    rearrange J W r σ (onSlot J W r (σ i) M) = onSlot J W r i M := by
  ext p q : 1
  obtain ⟨a,rfl⟩ := (pack J W r).surjective p
  obtain ⟨b,rfl⟩ := (pack J W r).surjective q
  have active (x : Register J W r) :
      (split J W r (σ i) (basis J W r σ.symm x)).1 = (split J W r i x).1 := by
    change finProdFinEquiv (x.1, x.2.1 (σ.symm (σ i))) = finProdFinEquiv (x.1, x.2.1 i)
    rw [Equiv.symm_apply_apply]
  simp only [rearrange_entry, onSlot_entry, spectators_eq, active]

/-- The fixed forward gate has exactly the selected logical action in the
current frame. No counter is an input to that gate. -/
theorem forward_rearrange (σ : Equiv.Perm (Fin W)) (i : Fin W) :
    rearrange J W r σ (forward J W r (σ i)) = (forward J W r i : Operator (dim J W r)) :=
  onSlot_rearrange J W r σ i _

/-- Reading the active prepared workspace gives the selected local trial label. -/
def readOnSlot (i : Fin W) (j : Fin (dim J W r)) : Option X :=
  TrialDilation.readLabel J (split J W r i ((pack J W r).symm j)).1

theorem readOnSlot_rearrange (σ : Equiv.Perm (Fin W)) (i : Fin W) (j : Fin (dim J W r)) :
    readOnSlot J W r i (packed J W r σ j) = readOnSlot J W r (σ i) j := by
  simp only [readOnSlot, packed, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem rearrange_trans (σ τ : Equiv.Perm (Fin W)) (ρ : Operator (dim J W r)) :
    rearrange J W r τ (rearrange J W r σ ρ) = rearrange J W r (τ.trans σ) ρ := by
  ext p q : 1
  obtain ⟨a,rfl⟩ := (pack J W r).surjective p
  obtain ⟨b,rfl⟩ := (pack J W r).surjective q
  simp only [rearrange_entry]
  rfl

@[simp] theorem rearrange_refl (ρ : Operator (dim J W r)) :
    rearrange J W r (Equiv.refl _) ρ = ρ := by
  ext p q : 1
  obtain ⟨a,rfl⟩ := (pack J W r).surjective p
  obtain ⟨b,rfl⟩ := (pack J W r).surjective q
  rw [rearrange_entry]
  rfl

/-- Relabelling leaves the unnormalized weight of every branch unchanged. -/
theorem rearrange_trace (σ : Equiv.Perm (Fin W)) (ρ : Operator (dim J W r)) :
    (rearrange J W r σ ρ).trace = ρ.trace :=
  (packed J W r σ).symm.sum_comp (fun i => ρ i i)

section Coarse

variable {Y : Type} [Fintype Y]

omit [Fintype Y] in
private theorem onSlot_select (i : Fin W) (read : Fin (d * InstrumentDilation.workspace J) → Y) (c : Y) :
    onSlot J W r i (OwfCommit.GroupedRepair.select read c) =
      OwfCommit.GroupedRepair.select (fun j => read (split J W r i ((pack J W r).symm j)).1) c := by
  ext p q : 1
  obtain ⟨a,rfl⟩ := (pack J W r).surjective p
  obtain ⟨b,rfl⟩ := (pack J W r).surjective q
  rw [onSlot_entry]
  by_cases same : a = b
  · subst b
    simp [OwfCommit.GroupedRepair.select]
  · have packed_ne := fun h => same ((pack J W r).injective h)
    by_cases spec : (split J W r i a).2 = (split J W r i b).2
    · have local_ne := fun h => same ((split J W r i).injective (Prod.ext h spec))
      simp [OwfCommit.GroupedRepair.select, spec, Matrix.diagonal_apply_ne _ packed_ne,
        Matrix.diagonal_apply_ne _ local_ne]
    · simp [OwfCommit.GroupedRepair.select, spec, Matrix.diagonal_apply_ne _ packed_ne]

omit [Fintype Y] in
private theorem slot_projector (i : Fin W) (α : Option X → Y) (c : Y) :
    GroupedRepair.projector (forward J W r i) (α ∘ readOnSlot J W r i) c =
      onSlot J W r i (GroupedRepair.projector (TrialDilation.forward J)
        (α ∘ TrialDilation.readLabel J) c) := by
  unfold GroupedRepair.projector
  rw [OwfCommit.RetainedWorkspace.onSlot_mul, OwfCommit.RetainedWorkspace.onSlot_mul,
    OwfCommit.RetainedWorkspace.onSlot_adj, onSlot_select]
  rfl

/-- A coarse branch in the rotated frame equals the same whole branch
at the assigned logical slot. -/
theorem coarse_rearrange (σ : Equiv.Perm (Fin W)) (i : Fin W)
    (α : Option X → Y) (c : Y) (ρ : Operator (dim J W r)) :
    branchOperator (HeavyCoarseCycle.onSlotCycle J W r i α) c (rearrange J W r σ ρ) =
      rearrange J W r σ (branchOperator (HeavyCoarseCycle.onSlotCycle J W r (σ i) α) c ρ) := by
  let M := GroupedRepair.projector (TrialDilation.forward J) (α ∘ TrialDilation.readLabel J) c
  change (∑ _ : Fin 1, onSlot J W r i M * rearrange J W r σ ρ * (onSlot J W r i M)ᴴ) =
    rearrange J W r σ (∑ _ : Fin 1, onSlot J W r (σ i) M * ρ * (onSlot J W r (σ i) M)ᴴ)
  simp only [Fintype.sum_unique, rearrange_mul, rearrange_adj, onSlot_rearrange]

end Coarse

section Cyclic

variable [NeZero W]

/-- The one trial unitary used at every source iteration, including the
terminal iteration. -/
def fixedForward : unitaryGroup (Fin (dim J W r)) ℂ := forward J W r 0

def fixedRead : Fin (dim J W r) → Option X := readOnSlot J W r 0

/-- The one hidden advance between completed source iterations. -/
def advanceGate : unitaryGroup (Fin (dim J W r)) ℂ :=
  rearrangeGate J W r (finRotate W)

/-- The frame after `k` completed cycles. The exponent occurs only in the
description of the state. -/
def frame (k : ℕ) : Equiv.Perm (Fin W) := (finRotate W)^k

omit [NeZero W] in
@[simp] theorem frame_zero : frame W 0 = Equiv.refl _ := rfl

private theorem frame_front (k : ℕ) (live : k < W) :
    frame W k 0 = ⟨k,live⟩ := by
  induction k with
  | zero => simp [frame]
  | succ k ih =>
    rw [frame, pow_succ', Equiv.Perm.mul_apply,
      show (finRotate W ^ k) 0 = ⟨k,Nat.lt_of_succ_lt live⟩ from ih _, finRotate_apply]
    apply Fin.ext
    rw [Fin.val_add]
    simp [Nat.mod_eq_of_lt live]

omit [NeZero W] in
theorem advance_frame (k : ℕ) (ρ : Operator (dim J W r)) :
    rearrange J W r (finRotate W) (rearrange J W r (frame W k) ρ) =
      rearrange J W r (frame W (k+1)) ρ := by
  rw [rearrange_trans, frame, frame, pow_succ, Equiv.Perm.mul_def]

theorem fixedForward_at (k : ℕ) (live : k < W) :
    rearrange J W r (frame W k) (forward J W r ⟨k,live⟩) =
      (fixedForward J W r : Operator (dim J W r)) := by
  have step := forward_rearrange J W r (frame W k) 0
  rwa [frame_front W k live] at step

theorem fixedRead_at (k : ℕ) (live : k < W) (j : Fin (dim J W r)) :
    fixedRead J W r (packed J W r (frame W k) j) = readOnSlot J W r ⟨k,live⟩ j := by
  rw [fixedRead, readOnSlot_rearrange, frame_front W k live]

/-- Terminal preparation at a private stop leaves the whole logical trial
state in the current frame, ready for the corresponding fixed decoder. -/
theorem fixedPrepared_at (k : ℕ) (live : k < W) (ρ : Operator (dim J W r)) :
    (fixedForward J W r : Operator (dim J W r)) * rearrange J W r (frame W k) ρ *
      (fixedForward J W r : Operator (dim J W r))ᴴ =
    rearrange J W r (frame W k)
      ((forward J W r ⟨k,live⟩ : Operator (dim J W r)) * ρ *
        (forward J W r ⟨k,live⟩ : Operator (dim J W r))ᴴ) := by
  simp only [rearrange_mul, rearrange_adj, fixedForward_at J W r k live]

variable {Y : Type} [Fintype Y]

/-- Prepare with the fixed forward gate, project only on the coarse label,
then reverse on the same workspace. -/
def fixedCycle (α : Option X → Y) : Instrument Y (dim J W r) :=
  GroupedRepair.measure (fixedForward J W r) (α ∘ fixedRead J W r)

theorem fixedCycle_branch (α : Option X → Y) (c : Y) {q : ℕ}
    (ρ : JointOperator (dim J W r) q) :
    (fixedCycle J W r α).branch c ρ =
      (HeavyCoarseCycle.onSlotCycle J W r 0 α).branch c ρ := by
  let M := GroupedRepair.projector (TrialDilation.forward J) (α ∘ TrialDilation.readLabel J) c
  change (∑ _ : Fin 1, extendReference _ q
      (GroupedRepair.projector (forward J W r 0) (α ∘ readOnSlot J W r 0) c) * ρ *
      (extendReference _ q (GroupedRepair.projector (forward J W r 0) (α ∘ readOnSlot J W r 0) c))ᴴ) =
    ∑ _ : Fin 1, extendReference _ q (onSlot J W r 0 M) * ρ * (extendReference _ q (onSlot J W r 0 M))ᴴ
  rw [slot_projector]

/-- The coarse branch first uncomputes by the same forward gate's inverse.
The separate advance puts the next retained slot at the front. -/
def continuing (α : Option X → Y) : Instrument Y (dim J W r) :=
  preparedRead (advanceGate J W r) (fixedCycle J W r α)

theorem continuing_branch (α : Option X → Y) (c : Y) (ρ : Operator (dim J W r)) :
    branchOperator (continuing J W r α) c ρ =
      rearrange J W r (finRotate W)
        (branchOperator (HeavyCoarseCycle.onSlotCycle J W r 0 α) c ρ) := by
  have same := preparedRead_branch (advanceGate J W r) (fixedCycle J W r α) c (unitReference ρ)
  rw [fixedCycle_branch] at same
  simp only [unitReference_branch] at same
  refine (OwfCommit.RetainedWorkspace.unitReference_inj same).trans ?_
  let s := branchOperator (HeavyCoarseCycle.onSlotCycle J W r 0 α) c ρ
  let U : Operator (dim J W r) := advanceGate J W r
  change (∑ _ : Fin 1, U * s * Uᴴ) = rearrange J W r (finRotate W) s
  rw [Fintype.sum_unique]
  exact rearrangeGate_conj J W r (finRotate W) s

theorem continuing_at (k : ℕ) (live : k < W) (α : Option X → Y) (c : Y)
    (ρ : Operator (dim J W r)) :
    branchOperator (continuing J W r α) c (rearrange J W r (frame W k) ρ) =
      rearrange J W r (frame W (k+1))
        (branchOperator (HeavyCoarseCycle.onSlotCycle J W r ⟨k,live⟩ α) c ρ) := by
  rw [continuing_branch, coarse_rearrange, frame_front W k live, advance_frame]

/-- Every round uses the same physical front slot and advance. Only the
ordinary coarse decoding choice and observed outcome vary. -/
def rotatingHistory : (len : ℕ) → (Fin len → Option X → Y) → (Fin len → Y) →
    Operator (dim J W r) → Operator (dim J W r)
  | 0, _, _, ρ => ρ
  | len+1, α, h, ρ => rotatingHistory len (Fin.tail α) (Fin.tail h)
      (branchOperator (continuing J W r (α 0)) (h 0) ρ)

/-- The fixed physical circuit reproduces each chronological history in
its current frame. The interval bound excludes reuse before the last call. -/
theorem rotatingHistory_eq (α : Fin W → Option X → Y) (offset len : ℕ)
    (fits : offset+len ≤ W) (h : Fin len → Y) (ρ : Operator (dim J W r)) :
    rotatingHistory J W r len (fun j => α ⟨offset+j.val,by omega⟩) h
      (rearrange J W r (frame W offset) ρ) =
    rearrange J W r (frame W (offset+len))
      (HeavyCoarseCycle.historyBranch J W r α offset len fits h ρ) := by
  induction len generalizing offset ρ with
  | zero => rfl
  | succ len ih =>
    let here : Fin W := ⟨offset,by omega⟩
    let next := branchOperator (HeavyCoarseCycle.onSlotCycle J W r here (α here)) (h 0) ρ
    have decoder : Fin.tail (fun j : Fin (len+1) => α ⟨offset+j.val,by omega⟩) =
        (fun j : Fin len => α ⟨offset+1+j.val,by omega⟩) := by
      funext j
      apply congrArg α
      apply Fin.ext
      change offset+(j.val+1) = offset+1+j.val
      omega
    rw [rotatingHistory, decoder]
    change rotatingHistory J W r len (fun j => α ⟨offset+1+j.val,by omega⟩) (Fin.tail h)
        (branchOperator (continuing J W r (α here)) (h 0) (rearrange J W r (frame W offset) ρ)) =
      rearrange J W r (frame W (offset+(len+1)))
        (HeavyCoarseCycle.historyBranch J W r α (offset+1) len (by omega) (Fin.tail h) next)
    rw [continuing_at J W r offset here.isLt, ih (offset+1) (by omega) (Fin.tail h) next]
    congr 1
    exact congrArg (frame W) (by omega)

end Cyclic
end
end OwfCommit.HeavySlotRotation
