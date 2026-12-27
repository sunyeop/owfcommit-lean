import OwfCommit.Simulation.RetainedWorkspace

/-! A continuing source cycle measures one coarse record. It reverses the
trial with all compatible fine outcomes still coherent. -/
namespace OwfCommit.HeavyCoarseCycle

open Matrix ClassicalInteraction RecorderInstrument SourceRootReadout SourceStopExecution
open RetainedWorkspace
open scoped Classical ComplexOrder Kronecker
noncomputable section

open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair
open private OwfCommit.SourceStopExecution.Quantum.projector from OwfCommit.Recording.SourceStopExecution
open private OwfCommit.RecorderInstrument.linearGate_branch from OwfCommit.Recording.RecorderInstrument
open private OwfCommit.RetainedWorkspace.lift from OwfCommit.Simulation.RetainedWorkspace

private theorem fiber_projector {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (U : unitaryGroup (Fin d) ℂ) (read : Fin d → X) (α : X → Y) (c : Y) :
    GroupedRepair.projector U (α ∘ read) c =
      ∑ x ∈ Finset.univ.filter (fun x => α x = c), GroupedRepair.projector U read x := by
  have select_fiber : OwfCommit.GroupedRepair.select (α ∘ read) c =
      ∑ x ∈ Finset.univ.filter (fun x => α x = c), OwfCommit.GroupedRepair.select read x := by
    ext a b : 1
    by_cases same : a = b
    · subst b
      simp [OwfCommit.GroupedRepair.select,Matrix.sum_apply]
    · simp [OwfCommit.GroupedRepair.select,Matrix.sum_apply,same]
  unfold GroupedRepair.projector
  rw [select_fiber,Matrix.mul_sum,Matrix.sum_mul]

private theorem extend_mul {d r : ℕ} (M N : Operator d) :
    extendReference d r (M * N) = extendReference d r M * extendReference d r N := by
  change (M*N) ⊗ₖ (1 : Operator r) = (M ⊗ₖ (1 : Operator r)) * (N ⊗ₖ (1 : Operator r))
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

private theorem extend_adj {d r : ℕ} (M : Operator d) :
    extendReference d r Mᴴ = (extendReference d r M)ᴴ := by
  change Mᴴ ⊗ₖ (1 : Operator r) = (M ⊗ₖ (1 : Operator r))ᴴ
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} (J : Instrument X d)

private abbrev localDim := d * InstrumentDilation.workspace J
private abbrev read := TrialDilation.readLabel J
private abbrev U := TrialDilation.forward J

/-- A basis decoder can use the chosen site and fingerprint seed in its
closure. Only its coarse output is recorded by the continuing trial. -/
def cycle (α : Option X → Y) : Instrument Y (localDim J) :=
  GroupedRepair.measure (U J) (α ∘ read J)

/-- This is the actual rotate, coarse projective read, and uncompute
branch, with an arbitrary untouched reference. -/
theorem physical_branch (α : Option X → Y) (c : Y) {r : ℕ}
    (ρ : JointOperator (localDim J) r) :
    (reverseGate (U J)).branch ()
      ((Quantum.measure (α ∘ read J)).branch c ((applyGate (U J)).branch () ρ)) =
        (cycle J α).branch c ρ := by
  let sel := OwfCommit.GroupedRepair.select (α ∘ read J) c
  let V := extendReference (localDim J) r (U J : Operator (localDim J))
  let Q := extendReference (localDim J) r sel
  have measure_branch (σ : JointOperator (localDim J) r) :
      (Quantum.measure (α ∘ read J)).branch c σ = Q * σ * Qᴴ := by
    change (∑ _ : Fin 1, Q * σ * Qᴴ) = _
    exact Fintype.sum_unique _
  rw [cycle,GroupedRepair.measure_branch,applyGate,reverseGate,
    OwfCommit.RecorderInstrument.linearGate_branch,measure_branch,
    OwfCommit.RecorderInstrument.linearGate_branch]
  have pulled :
      extendReference (localDim J) r (GroupedRepair.projector (U J) (α ∘ read J) c) = Vᴴ * Q * V := by
    unfold GroupedRepair.projector
    rw [extend_mul,extend_mul,extend_adj]
  change extendReference (localDim J) r (U J : Operator (localDim J))ᴴ *
      (Q * (V * ρ * Vᴴ) * Qᴴ) * (extendReference (localDim J) r (U J : Operator (localDim J))ᴴ)ᴴ =
    extendReference (localDim J) r (GroupedRepair.projector (U J) (α ∘ read J) c) * ρ *
      (extendReference (localDim J) r (GroupedRepair.projector (U J) (α ∘ read J) c))ᴴ
  rw [extend_adj,pulled]
  simp only [V,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype Y] in
/-- The projector for a coarse outcome is the sum over its fine fiber,
pulled back through the same physical trial unitary. -/
theorem projector_fiber (α : Option X → Y) (c : Y) :
    GroupedRepair.projector (U J) (α ∘ read J) c =
      ∑ x ∈ Finset.univ.filter (fun x => α x = c), GroupedRepair.projector (U J) (read J) x :=
  fiber_projector _ _ _ _

/-- The entire fine-fiber sum sandwiches the original state. -/
theorem branch_fiber (α : Option X → Y) (c : Y) {r : ℕ}
    (ρ : JointOperator (localDim J) r) :
    (cycle J α).branch c ρ =
      let Q := ∑ x ∈ Finset.univ.filter (fun x => α x = c),
        extendReference (localDim J) r (GroupedRepair.projector (U J) (read J) x)
      Q * ρ * Qᴴ := by
  rw [cycle,GroupedRepair.measure_branch,projector_fiber, map_sum]

/-- Different fine labels in the same fiber still occur as cross terms
in this unnormalized branch, also on entangled input. -/
theorem branch_cross_terms (α : Option X → Y) (c : Y) {r : ℕ}
    (ρ : JointOperator (localDim J) r) :
    (cycle J α).branch c ρ =
      ∑ x ∈ Finset.univ.filter (fun x => α x = c),
        ∑ y ∈ Finset.univ.filter (fun y => α y = c),
          extendReference (localDim J) r (GroupedRepair.projector (U J) (read J) x) * ρ *
            (extendReference (localDim J) r (GroupedRepair.projector (U J) (read J) y))ᴴ := by
  rw [branch_fiber]
  dsimp only
  let fiber := Finset.univ.filter (fun x => α x = c)
  let M := fun x => extendReference (localDim J) r (GroupedRepair.projector (U J) (read J) x)
  change (∑ x ∈ fiber, M x) * ρ * (∑ x ∈ fiber, M x)ᴴ =
    ∑ x ∈ fiber, ∑ y ∈ fiber, M x * ρ * (M y)ᴴ
  have adj : (∑ x ∈ fiber, M x)ᴴ = ∑ x ∈ fiber, (M x)ᴴ := by
    ext a b : 1
    simp only [Matrix.conjTranspose_apply,Matrix.sum_apply,star_sum]
  rw [adj,Matrix.sum_mul,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Matrix.mul_sum _ _ _

section Slots

variable (W r : ℕ) (i : Fin W)

/-- Lift the actual coarse trial to just the selected workspace. -/
def onSlotCycle (α : Option X → Y) : Instrument Y (dim J W r) :=
  OwfCommit.RetainedWorkspace.lift J W r i (cycle J α)

theorem onSlot_branch_fiber (α : Option X → Y) (c : Y) {q : ℕ}
    (ρ : JointOperator (dim J W r) q) :
    (onSlotCycle J W r i α).branch c ρ =
      let Q := ∑ x ∈ Finset.univ.filter (fun x => α x = c),
        extendReference (dim J W r) q (onSlot J W r i (GroupedRepair.projector (U J) (read J) x))
      Q * ρ * Qᴴ := by
  let K := extendReference (dim J W r) q (onSlot J W r i (GroupedRepair.projector (U J) (α ∘ read J) c))
  change (∑ _ : Fin 1, K * ρ * Kᴴ) = _
  rw [Fintype.sum_unique]
  dsimp only [K]
  rw [projector_fiber,map_sum,map_sum]

/-- Even a coarse branch cannot disturb a blank workspace on another
slot. Both matrix indices keep their exact original spectator support. -/
theorem onSlot_preserves_blank {j : Fin W} (other : j ≠ i) (α : Option X → Y) (c : Y)
    (ρ : Operator (dim J W r)) (blank : BlankAt J W r j ρ) :
    BlankAt J W r j (branchOperator (onSlotCycle J W r i α) c ρ) := by
  let M := GroupedRepair.projector (U J) (α ∘ read J) c
  let K := onSlot J W r i M
  let pack := Fintype.equivFin (Register J W r)
  have sameSlot (a b : Register J W r) (different : a.2.1 j ≠ b.2.1 j) :
      K (pack a) (pack b) = 0 := by
    have spectators : (split J W r i a).2 ≠ (split J W r i b).2 :=
      fun same => different (congrArg (fun s : Spectator J W r i => s.1 ⟨j,other⟩) same)
    change onSlot J W r i M (Fintype.equivFin (Register J W r) a) (Fintype.equivFin (Register J W r) b) = 0
    rw [onSlot_entry,ite_eq_right spectators]
  intro a b off
  change (∑ _ : Fin 1, K * ρ * Kᴴ) (pack a) (pack b) = 0
  rw [Fintype.sum_unique,Matrix.mul_apply,← pack.sum_comp]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Matrix.mul_apply,← pack.sum_comp,Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases left : u.2.1 j = InstrumentDilation.blank J
  · by_cases right : v.2.1 j = InstrumentDilation.blank J
    · rcases off with outLeft | outRight
      · rw [sameSlot a u (by rwa [left]),zero_mul,zero_mul]
      · rw [Matrix.conjTranspose_apply,sameSlot b v (by rwa [right]),star_zero,mul_zero]
    · rw [blank u v (Or.inr right),mul_zero,zero_mul]
  · rw [blank u v (Or.inl left),mul_zero,zero_mul]

omit i in
/-- An individual history composes actual coarse branches on successive
fresh slots. Its site and fingerprint map may differ at each slot. -/
def historyBranch (α : Fin W → Option X → Y) :
    (offset len : ℕ) → offset+len ≤ W → (Fin len → Y) →
      Operator (dim J W r) → Operator (dim J W r)
  | _,0,_,_,ρ => ρ
  | offset,len+1,fits,h,ρ =>
    let here : Fin W := ⟨offset,by omega⟩
    historyBranch α (offset+1) len (by omega) (Fin.tail h)
      (branchOperator (onSlotCycle J W r here (α here)) (h 0) ρ)

omit i in
theorem history_preserves_blank (α : Fin W → Option X → Y) (offset len : ℕ)
    (fits : offset+len ≤ W) (j : Fin W) (outside : j.val < offset ∨ offset+len ≤ j.val)
    (h : Fin len → Y) (ρ : Operator (dim J W r)) (blank : BlankAt J W r j ρ) :
    BlankAt J W r j (historyBranch J W r α offset len fits h ρ) := by
  induction len generalizing offset ρ with
  | zero => exact blank
  | succ len ih =>
    let here : Fin W := ⟨offset,by omega⟩
    have different : j ≠ here := by
      intro same
      have val : j.val = offset := congrArg Fin.val same
      omega
    have next : j.val < offset+1 ∨ offset+1+len ≤ j.val := by omega
    exact ih (offset+1) (by omega) next (Fin.tail h) _
      (onSlot_preserves_blank J W r here different (α here) (h 0) ρ blank)

end Slots
end
end OwfCommit.HeavyCoarseCycle
