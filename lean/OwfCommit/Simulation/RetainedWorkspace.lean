import OwfCommit.Recording.Estimates.TrialDilation
import OwfCommit.Recording.SourceRootReadout

/-!
# Recording trials in separate workspace slots

Each cycle applies the forward unitary to the data and its designated
slot, measures a word and reverses on the same slot. The other slots and
the reference act as spectators. In particular, unused blank slots remain
blank on every branch.
-/
namespace OwfCommit.RetainedWorkspace

open Matrix ClassicalInteraction RecorderInstrument InstrumentComposition
open SourceRootReadout
open scoped Classical Kronecker ENNReal
noncomputable section

variable {X : Type} [Fintype X] {d : ℕ} (I : Instrument X d) (W r : ℕ)

abbrev Work := Fin (InstrumentDilation.workspace I)
abbrev Register := Fin d × ((Fin W → Work I) × Fin r)
abbrev dim := Fintype.card (Register I W r)
private abbrev Local := d * InstrumentDilation.workspace I

variable (i : Fin W)

abbrev Spectator := ({j : Fin W // j ≠ i} → Work I) × Fin r
abbrev spectators := Fintype.card (Spectator I W r i)

/-- Expose the data and selected workspace, with the other slots and
external reference left together as a spectator. -/
def split : Register I W r ≃ Fin (Local I) × Spectator I W r i where
  toFun p := (finProdFinEquiv (p.1,p.2.1 i),fun j => p.2.1 j,p.2.2)
  invFun p :=
    let a := (finProdFinEquiv : Fin d × Work I ≃ Fin (Local I)).symm p.1
    (a.1,(fun j => if h : j = i then a.2 else p.2.1 ⟨j,h⟩),p.2.2)
  left_inv := by
    rintro ⟨a,s,u⟩
    simp only [Equiv.symm_apply_apply,Prod.mk.injEq,true_and,and_true]
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  right_inv := by
    rintro ⟨a,s,u⟩
    simp only [Prod.mk.injEq,and_true]
    constructor
    · simp only [dite_true]
      exact (finProdFinEquiv : Fin d × Work I ≃ Fin (Local I)).apply_symm_apply a
    · funext j
      exact dite_eq_right j.property

private def layout : Fin (dim I W r) ≃ Fin (Local I) × Fin (spectators I W r i) :=
  (Fintype.equivFin (Register I W r)).symm.trans
    ((split I W r i).trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)))

/-- Act with the identity on every previous and future slot and on the
reference, regardless of correlations with the data. -/
def onSlot : Operator (Local I) →ₗ[ℂ] Operator (dim I W r) :=
  (Matrix.reindexLinearEquiv ℂ ℂ (layout I W r i).symm (layout I W r i).symm).toLinearMap.comp
    (Matrix.kroneckerBilinear.flip (1 : Operator (spectators I W r i)))

theorem onSlot_eq (M : Operator (Local I)) : onSlot I W r i M =
    (M ⊗ₖ (1 : Operator (spectators I W r i))).submatrix (layout I W r i) (layout I W r i) := rfl

private theorem onSlot_adj (M : Operator (Local I)) :
    onSlot I W r i Mᴴ = (onSlot I W r i M)ᴴ := by
  simp only [onSlot_eq,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

private theorem onSlot_mul (M N : Operator (Local I)) :
    onSlot I W r i (M * N) = onSlot I W r i M * onSlot I W r i N := by
  rw [onSlot_eq,onSlot_eq,onSlot_eq,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul]

private theorem onSlot_one : onSlot I W r i 1 = 1 := by
  rw [onSlot_eq,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

theorem onSlot_entry (M : Operator (Local I)) (p q : Register I W r) :
    onSlot I W r i M (Fintype.equivFin _ p) (Fintype.equivFin _ q) =
      if (split I W r i p).2 = (split I W r i q).2 then
        M (split I W r i p).1 (split I W r i q).1 else 0 := by
  simp only [onSlot_eq,Matrix.submatrix_apply,layout,Equiv.trans_apply,Equiv.symm_apply_apply]
  change M (split I W r i p).1 (split I W r i q).1 * (1 : Operator (spectators I W r i))
    (Fintype.equivFin _ (split I W r i p).2) (Fintype.equivFin _ (split I W r i q).2) = _
  simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq,mul_ite,mul_one,mul_zero]

private def lift {Y : Type} [Fintype Y] (J : Instrument Y (Local I)) : Instrument Y (dim I W r) where
  rank := J.rank
  kraus y k := onSlot I W r i (J.kraus y k)
  complete := by
    simp only [← onSlot_adj,← onSlot_mul,← map_sum,J.complete,onSlot_one]

/-- The same native forward unitary acts on any designated slot. -/
def forward : Matrix.unitaryGroup (Fin (dim I W r)) ℂ :=
  ⟨onSlot I W r i (TrialDilation.forward I), Matrix.mem_unitaryGroup_iff'.mpr (by
    change (onSlot I W r i (TrialDilation.forward I))ᴴ * onSlot I W r i (TrialDilation.forward I) = 1
    rw [← onSlot_adj,← onSlot_mul,show (TrialDilation.forward I : Operator (Local I))ᴴ *
      TrialDilation.forward I = 1 from Matrix.mem_unitaryGroup_iff'.mp (TrialDilation.forward I).property,onSlot_one])⟩

/-- The completed cycle measures the word and reverses on the same slot.
The outer `none` is the unread blank of the local dilation. -/
def cycle : Instrument (Option X) (dim I W r) :=
  lift I W r i (GroupedRepair.measure (TrialDilation.forward I) (TrialDilation.readLabel I))

/-- Keep the measured terminal workspace prepared for physical readout. -/
def terminal : Instrument (Option X) (dim I W r) :=
  preparedRead (forward I W r i) (cycle I W r i)

/-- Reversing the prepared terminal workspace recovers the completed
cycle branch exactly, with any reference still attached. -/
theorem reverse_terminal {q : ℕ} (ρ : JointOperator (dim I W r) q) (x : Option X) :
    (reverseGate (forward I W r i)).branch () ((terminal I W r i).branch x ρ) =
      (cycle I W r i).branch x ρ := by
  rw [terminal,preparedRead_branch,reverse_applyGate]

/-- A cycle cannot change any spectator basis coordinate. -/
theorem cycle_entry_zero (x : Option X) (k : Fin ((cycle I W r i).rank x))
    (p q : Register I W r) (different : (split I W r i p).2 ≠ (split I W r i q).2) :
    ((cycle I W r i).kraus x k) (Fintype.equivFin _ p) (Fintype.equivFin _ q) = 0 := by
  change onSlot I W r i (GroupedRepair.projector (TrialDilation.forward I)
    (TrialDilation.readLabel I) x) (Fintype.equivFin _ p) (Fintype.equivFin _ q) = _
  rw [onSlot_entry,ite_eq_right different]

/-- Both indices of a state are supported on the designated blank slot. -/
def BlankAt (j : Fin W) (ρ : Operator (dim I W r)) : Prop :=
  ∀ p q : Register I W r,
    p.2.1 j ≠ InstrumentDilation.blank I ∨ q.2.1 j ≠ InstrumentDilation.blank I →
      ρ (Fintype.equivFin _ p) (Fintype.equivFin _ q) = 0

/-- Every already blank spectator slot remains blank on each recorded
branch, even before normalizing its posterior. -/
theorem cycle_preserves_blank {j : Fin W} (other : j ≠ i) (x : Option X) (ρ : Operator (dim I W r))
    (blank : BlankAt I W r j ρ) : BlankAt I W r j (branchOperator (cycle I W r i) x ρ) := by
  intro p q off
  unfold branchOperator
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  let K := (cycle I W r i).kraus x k
  let pack := Fintype.equivFin (Register I W r)
  have sameSlot (u v : Register I W r) (ne : u.2.1 j ≠ v.2.1 j) : K (pack u) (pack v) = 0 :=
    cycle_entry_zero I W r i x k u v (fun eq => ne (congrArg (fun p : Spectator I W r i => p.1 ⟨j,other⟩) eq))
  change (K * ρ * Kᴴ) (pack p) (pack q) = _
  rw [Matrix.mul_apply,← pack.sum_comp]
  apply Finset.sum_eq_zero
  intro v _
  rcases off with hp | hq
  · have zero : (K * ρ) (pack p) (pack v) = 0 := by
      rw [Matrix.mul_apply,← pack.sum_comp]
      apply Finset.sum_eq_zero
      intro u _
      by_cases h : u.2.1 j = InstrumentDilation.blank I
      · rw [sameSlot p u (by simpa only [h] using hp),zero_mul]
      · rw [blank u v (Or.inl h),mul_zero]
    rw [zero,zero_mul]
  · by_cases h : v.2.1 j = InstrumentDilation.blank I
    · rw [Matrix.conjTranspose_apply,sameSlot q v (by simpa only [h] using hq),star_zero,mul_zero]
    · have zero : (K * ρ) (pack p) (pack v) = 0 := by
        rw [Matrix.mul_apply,← pack.sum_comp]
        apply Finset.sum_eq_zero
        intro u _
        rw [blank u v (Or.inr h),mul_zero]
      rw [zero,zero_mul]

/-- Run distinct slots in increasing order and retain every classical word
outcome in the history. The inverse never uses that history as workspace. -/
def cycles : (offset len : ℕ) → offset + len ≤ W → Instrument (Fin len → Option X) (dim I W r)
  | _,0,_ => sample (PMF.pure fun k => k.elim0) (dim I W r)
  | offset,len+1,fits =>
    thenBranch (cycle I W r ⟨offset,by omega⟩) fun x =>
      thenBranch (cycles (offset+1) len (by omega)) fun history =>
        sample (PMF.pure (Fin.cons x history)) (dim I W r)

theorem cycles_succ_branch {q : ℕ} (offset len : ℕ) (fits : offset + (len+1) ≤ W)
    (x : Option X) (h : Fin len → Option X) (ρ : JointOperator (dim I W r) q) :
    (cycles I W r offset (len+1) fits).branch (Fin.cons x h) ρ =
      (cycles I W r (offset+1) len (by omega)).branch h
        ((cycle I W r ⟨offset,by omega⟩).branch x ρ) := by
  rw [cycles,thenBranch_branch]
  rw [Finset.sum_eq_single x]
  · rw [thenBranch_branch]
    rw [Finset.sum_eq_single h]
    · rw [sample_branch]
      simp
    · intro other _ ne
      rw [sample_branch]
      have different : (Fin.cons x h : Fin (len+1) → Option X) ≠ Fin.cons x other := fun eq =>
        ne (funext fun k => by simpa using (congrFun eq k.succ).symm)
      simp [PMF.pure_apply,different]
    · simp
  · intro other _ ne
    rw [thenBranch_branch]
    apply Finset.sum_eq_zero
    intro history _
    rw [sample_branch]
    have different : (Fin.cons x h : Fin (len+1) → Option X) ≠ Fin.cons other history := fun eq =>
      ne (by simpa using (congrFun eq 0).symm)
    simp [PMF.pure_apply,different]
  · simp

private theorem unitReference_inj {m : ℕ} : Function.Injective (unitReference (d := m)) := by
  intro p q same
  ext a b : 1
  exact congrArg (fun M : JointOperator m 1 => M (a,0) (b,0)) same

/-- Every slot outside the interval of completed trials retains its blank
state on each conditional history. -/
theorem cycles_preserve_blank (offset len : ℕ) (fits : offset+len ≤ W)
    (j : Fin W) (outside : j.val < offset ∨ offset+len ≤ j.val)
    (h : Fin len → Option X) (ρ : Operator (dim I W r)) (blank : BlankAt I W r j ρ) :
    BlankAt I W r j (branchOperator (cycles I W r offset len fits) h ρ) := by
  induction len generalizing offset ρ with
  | zero =>
    have same : h = (fun k : Fin 0 => k.elim0) := Subsingleton.elim _ _
    subst h
    have state : branchOperator (cycles I W r offset 0 fits) (fun k => k.elim0) ρ = ρ := by
      apply unitReference_inj
      rw [← unitReference_branch,cycles,sample_branch]
      simp
    rwa [state]
  | succ len ih =>
    let first : Fin W := ⟨offset,by omega⟩
    have different : j ≠ first := by intro same; subst j; change offset < offset ∨ offset+len+1 ≤ offset at outside; omega
    let rest := branchOperator (cycle I W r first) (h 0) ρ
    have restBlank : BlankAt I W r j rest := cycle_preserves_blank I W r first different (h 0) ρ blank
    have next : j.val < offset+1 ∨ (offset+1)+len ≤ j.val := by omega
    have state := cycles_succ_branch I W r offset len fits (h 0) (Fin.tail h) (unitReference ρ)
    rw [Fin.cons_self_tail,unitReference_branch,unitReference_branch,unitReference_branch] at state
    rw [unitReference_inj state]
    exact ih (offset+1) (by omega) next (Fin.tail h) rest restBlank

/-- Initialize just the designated slot. The input data may be entangled
with every spectator. -/
def onBlank (ρ : JointOperator d (spectators I W r i)) : Operator (dim I W r) :=
  let Z := TrialDilation.init I ⊗ₖ (1 : Operator (spectators I W r i))
  (Z * ρ * Zᴴ).submatrix (layout I W r i) (layout I W r i)

private theorem trace_onBlank (M : Operator (Local I)) (ρ : JointOperator d (spectators I W r i)) :
    (onSlot I W r i M * onBlank I W r i ρ).trace =
      ((((TrialDilation.init I)ᴴ * (M * TrialDilation.init I)) ⊗ₖ
        (1 : Operator (spectators I W r i))) * ρ).trace := by
  let Z := TrialDilation.init I ⊗ₖ (1 : Operator (spectators I W r i))
  let K := M ⊗ₖ (1 : Operator (spectators I W r i))
  rw [onSlot_eq,onBlank,Matrix.submatrix_mul_equiv]
  calc
    _ = (K * (Z * ρ * Zᴴ)).trace := (layout I W r i).sum_comp _
    _ = (Zᴴ * (K * Z) * ρ).trace := by
      simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_cycle (K * Z) ρ Zᴴ)
    _ = _ := by
      simp only [Z,K, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem local_projector (x : X) :
    GroupedRepair.projector (TrialDilation.forward I) (TrialDilation.readLabel I) (some x) =
      TrialDilation.pulledProjector I (fun y => decide (y = x)) := by
  unfold GroupedRepair.projector TrialDilation.pulledProjector TrialDilation.projector
  congr 1
  congr 1
  apply congrArg Matrix.diagonal
  funext j
  cases eq : TrialDilation.readLabel I j <;> simp [eq]

private theorem branchTrace (J : Instrument X d) (x : X) (ρ : Operator d) :
    (branchOperator J x ρ).trace = (TrialDilation.effect J x * ρ).trace := by
  simp only [branchOperator,TrialDilation.effect,Matrix.trace_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Matrix.trace_mul_cycle _ _ _

private theorem unitTrace (ρ : Operator d) : (unitReference ρ).trace = ρ.trace := by
  simp only [unitReference,Matrix.trace,Matrix.diag,Matrix.submatrix_apply,Fintype.sum_prod_type,Fintype.sum_unique]

private theorem trace_reduced {q : ℕ} (K : Operator d) (ρ : JointOperator d q) :
    ((K ⊗ₖ (1 : Operator q)) * ρ).trace = (K * reduced ρ).trace := by
  have entry (a b : Fin d) (u v : Fin q) :
      (K ⊗ₖ (1 : Operator q)) (a,u) (b,v) = if u = v then K a b else 0 := by
    rw [Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero]
  simp only [reduced,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
    entry,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Matrix.sum_apply,Matrix.submatrix_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- With the selected slot blank, measuring any word has exactly the native
Born trace even with arbitrary states and correlations on the other slots. -/
theorem terminal_word_trace (x : X) (ρ : JointOperator d (spectators I W r i)) :
    ((terminal I W r i).branch (some x) (unitReference (onBlank I W r i ρ))).trace =
      (I.branch x ρ).trace := by
  rw [terminal,preparedRead_trace,unitReference_branch,unitTrace,branchTrace]
  change (((∑ j : Fin 1, _) : Operator (dim I W r)) * onBlank I W r i ρ).trace = _
  simp only [Fintype.sum_unique,cycle,lift,GroupedRepair.measure,local_projector,
    ← onSlot_adj,← onSlot_mul,TrialDilation.pulledProjector_hermitian,TrialDilation.pulledProjector_idempotent]
  rw [trace_onBlank,TrialDilation.compress_pulledProjector]
  simp only [decide_eq_true_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [branch_trace_reduced I,unitReference_branch,unitTrace,branchTrace]
  exact trace_reduced _ _

private theorem blank_pullback :
    GroupedRepair.projector (TrialDilation.forward I) (TrialDilation.readLabel I) none *
      TrialDilation.init I = 0 := by
  let diag := Matrix.diagonal (fun j => if TrialDilation.readLabel I j = none then (1 : ℂ) else 0)
  change (TrialDilation.forward I : Operator (Local I))ᴴ * diag *
    (TrialDilation.forward I : Operator (Local I)) * TrialDilation.init I = _
  have zero : diag * InstrumentDilation.embed I = 0 := by
    ext j k : 1
    obtain ⟨⟨a,record⟩,rfl⟩ := (InstrumentDilation.coordinate I).surjective j
    cases record <;> simp [diag,Matrix.diagonal_mul,TrialDilation.readLabel]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,TrialDilation.forward_initialized,zero,Matrix.mul_zero]

private theorem onSlot_blank_zero (M : Operator (Local I)) (vanishes : M * TrialDilation.init I = 0)
    (ρ : JointOperator d (spectators I W r i)) : onSlot I W r i M * onBlank I W r i ρ = 0 := by
  rw [onSlot_eq,onBlank,Matrix.submatrix_mul_equiv,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul,vanishes,Matrix.one_mul]
  simp

/-- The extra blank label is impossible after a forward run from an
initialized slot. Native failure still has its own ordinary word label. -/
theorem terminal_blank_trace (ρ : JointOperator d (spectators I W r i)) :
    ((terminal I W r i).branch none (unitReference (onBlank I W r i ρ))).trace = 0 := by
  rw [terminal,preparedRead_trace,unitReference_branch,unitTrace,branchTrace]
  change (((∑ j : Fin 1, _) : Operator (dim I W r)) * onBlank I W r i ρ).trace = _
  simp only [Fintype.sum_unique,cycle,lift,GroupedRepair.measure]
  rw [Matrix.mul_assoc,onSlot_blank_zero _ _ _ _ _ (blank_pullback I),Matrix.mul_zero,Matrix.trace_zero]

end
end OwfCommit.RetainedWorkspace
