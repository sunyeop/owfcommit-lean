import OwfCommit.Circuits.Gates.FiniteGateSet
import OwfCommit.Arguments.Soundness.EdgeDephasing
import OwfCommit.Simulation.Implementation.PhaseReflection

/-! Exact flags and workspace tests in the fixed addressed alphabet. -/
namespace OwfCommit.FiniteFlagPhase

open Matrix SimulatorCost FiniteGateSet SZKPhaseColumns SZKPhaseToggle
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

abbrev WireWord (q : ℕ) := List (Step gates (2^q))

def mark {q : ℕ} (flag : Fin q) : WireWord q := [stepOf (.t flag),stepOf (.t flag)]

def markRaw {q : ℕ} (flag : Fin q) : List RawStep := [⟨.t flag.val,false⟩,⟨.t flag.val,false⟩]

@[simp] theorem mark_length {q : ℕ} (flag : Fin q) : (mark flag).length = 2 := rfl

@[simp] theorem decode_markRaw {q : ℕ} (flag : Fin q) :
    (markRaw flag).mapM (decodeStep q) = some (mark flag) := by
  change [⟨(Local.t flag).raw,false⟩,⟨(Local.t flag).raw,false⟩].mapM (decodeStep q) = _
  simp only [List.mapM_cons,decodeStep_raw,mark]
  rfl

noncomputable section

def phaseValue (hit : Bool) : ℂ := if hit then Complex.I else 1

def logicalPhase {d : ℕ} (flag : Fin d → Bool) : Operator d :=
  1 + (Complex.I-1) • EdgeDephasing.selectionProjector flag

theorem logicalPhase_diagonal {d : ℕ} (flag : Fin d → Bool) :
    logicalPhase flag = Matrix.diagonal (phaseValue ∘ flag) := by
  ext i j : 1
  by_cases same : i = j
  · subst j
    cases h : flag i <;>
      simp [logicalPhase,EdgeDephasing.selectionProjector,phaseValue,Matrix.add_apply,Matrix.smul_apply,h]
  · simp [logicalPhase,EdgeDephasing.selectionProjector,Matrix.add_apply,Matrix.smul_apply,same]

private theorem t_diagonal {q : ℕ} (flag : Fin q) :
    (phaseT flag).val = Matrix.diagonal (tFactor flag ∘ (basis q).symm) := by
  ext i j : 1
  obtain ⟨before,rfl⟩ := (basis q).surjective j
  obtain ⟨after,rfl⟩ := (basis q).surjective i
  rw [t_entry,Matrix.diagonal_apply]
  simp only [(basis q).injective.eq_iff,Function.comp_apply,Equiv.symm_apply_apply]
  split <;> simp_all

theorem mark_exact {q : ℕ} (flag : Fin q) :
    run (mark flag) = logicalPhase (fun i => (basis q).symm i flag) := by
  simp only [mark,run,step_forward,Local.denote,Matrix.one_mul,t_diagonal,Matrix.diagonal_mul_diagonal]
  rw [logicalPhase_diagonal]
  congr 1
  funext i
  cases selected : (basis q).symm i flag
  · simp [phaseValue,tFactor,selected]
  · simpa [phaseValue,tFactor,selected] using SZKPhaseAngles.angle_square 0

/-- Each nonzero element of the embedding lies in the corresponding
physical flags sector. The columns need not be basis vectors. -/
def Carries {d w : ℕ} (E : Matrix (Fin w) (Fin d) ℂ)
    (physical : Fin w → Bool) (logical : Fin d → Bool) : Prop :=
  ∀ i j, E i j ≠ 0 → physical i = logical j

theorem logicalPhase_intertwines {d w : ℕ} (E : Matrix (Fin w) (Fin d) ℂ)
    (physical : Fin w → Bool) (logical : Fin d → Bool) (flagged : Carries E physical logical) :
    logicalPhase physical * E = E * logicalPhase logical := by
  rw [logicalPhase_diagonal,logicalPhase_diagonal]
  ext i j : 1
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases supported : E i j = 0
  · simp [supported]
  · simp [Function.comp_apply,flagged i j supported,mul_comm]

/-- The original register only needs to carry the designated match flag.
The physical word is exactly two T gates. -/
theorem mark_intertwines {q d : ℕ} (flag : Fin q) (E : Matrix (Fin (2^q)) (Fin d) ℂ)
    (logical : Fin d → Bool) (flagged : Carries E (fun i => (basis q).symm i flag) logical) :
    run (mark flag) * E = E * (1 + (Complex.I-1) • EdgeDephasing.selectionProjector logical) := by
  rw [mark_exact]
  exact logicalPhase_intertwines E _ logical flagged

def computePhase {q : ℕ} (compute : WireWord q) (flag : Fin q) : WireWord q :=
  compute ++ mark flag ++ backward compute

@[simp] theorem computePhase_length {q : ℕ} (compute : WireWord q) (flag : Fin q) :
    (computePhase compute flag).length = 2 * compute.length + 2 := by
  simp [computePhase,backward]
  omega

/-- A coherent flag computation can be undone after the exact phase.
This premise concerns the flag on initialized columns. -/
theorem computePhase_intertwines {q d : ℕ} (compute : WireWord q) (flag : Fin q)
    (E : Matrix (Fin (2^q)) (Fin d) ℂ) (logical : Fin d → Bool)
    (flagged : Carries (run compute * E) (fun i => (basis q).symm i flag) logical) :
    run (computePhase compute flag) * E = E * logicalPhase logical := by
  let U := run compute
  have unit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.mem_unitaryGroup_iff.mpr (run_unitary compute))
  have phase := mark_intertwines flag (U * E) logical flagged
  simp only [computePhase,run_append,run_backward]
  change Uᴴ * (run (mark flag) * U) * E = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,phase,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,unit,Matrix.one_mul]
  rfl

/-- Lower a reversible toggle to the fixed alphabet. Repeated controls
are equivalent to one control. -/
def lowerToggle {q : ℕ} (g : Toggle (Fin q)) : Local q :=
  match listed : g.controls with
  | [] => .x g.target
  | [a] => .cnot a g.target (by
      intro same
      apply g.distinct
      rw [listed,← same]
      simp)
  | a::b::rest =>
    have atarget : a ≠ g.target := by
      intro same
      apply g.distinct
      rw [listed,← same]
      simp
    have btarget : b ≠ g.target := by
      intro same
      apply g.distinct
      rw [listed,← same]
      simp
    if separate : a = b then .cnot a g.target atarget else .toffoli a b g.target separate atarget btarget

private theorem lower_entry {q : ℕ} (g : Toggle (Fin q)) (x y : Bits q) :
    (lowerToggle g).denote.val (basis q y) (basis q x) = if y = g.apply x then 1 else 0 := by
  obtain ⟨controls,target,arity,distinct⟩ := g
  cases controls with
  | nil => simp [lowerToggle,x_entry,Toggle.apply,SZKPhaseToggle.update]
  | cons a rest =>
    cases rest with
    | nil =>
      simp [lowerToggle,cnot_entry,Toggle.apply,SZKPhaseToggle.update]
    | cons b rest =>
      have none : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at arity; omega)
      subst rest
      by_cases repeated : a = b
      · simp [lowerToggle,repeated,cnot_entry,Toggle.apply,SZKPhaseToggle.update]
      · simp [lowerToggle,repeated,toffoli_entry,Toggle.apply,SZKPhaseToggle.update]

def reversibleWord {q : ℕ} (code : List (Toggle (Fin q))) : WireWord q :=
  code.map fun g => stepOf (lowerToggle g)

def reversibleRaw {q : ℕ} (code : List (Toggle (Fin q))) : List RawStep :=
  code.map fun g => ⟨(lowerToggle g).raw,false⟩

@[simp] theorem reversibleWord_length {q : ℕ} (code : List (Toggle (Fin q))) :
    (reversibleWord code).length = code.length := List.length_map _

private theorem decode_raw_steps {q : ℕ} (code : List (Toggle (Fin q))) (inverse : Bool) :
    (code.map fun g => (⟨(lowerToggle g).raw,inverse⟩ : RawStep)).mapM (decodeStep q) =
      some (code.map fun g => stepOf (lowerToggle g) inverse) := by
  induction code with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons,List.mapM_cons,decodeStep_raw,ih]
    rfl

@[simp] theorem decode_reversibleRaw {q : ℕ} (code : List (Toggle (Fin q))) :
    (reversibleRaw code).mapM (decodeStep q) = some (reversibleWord code) :=
  decode_raw_steps code false

def computeRaw {q : ℕ} (code : List (Toggle (Fin q))) (flag : Fin q) : List RawStep :=
  reversibleRaw code ++ markRaw flag ++ code.reverse.map (fun g => ⟨(lowerToggle g).raw,true⟩)

@[simp] theorem decode_computeRaw {q : ℕ} (code : List (Toggle (Fin q))) (flag : Fin q) :
    (computeRaw code flag).mapM (decodeStep q) = some (computePhase (reversibleWord code) flag) := by
  simp only [computeRaw,List.mapM_append,decode_reversibleRaw,decode_markRaw,decode_raw_steps]
  simp [computePhase,backward,reversibleWord,List.map_reverse,List.map_map,Function.comp_def,stepOf]

private def execPerm {q : ℕ} : List (Toggle (Fin q)) → Equiv.Perm (Bits q)
  | [] => Equiv.refl _
  | g::rest => (Function.Involutive.toPerm g.apply g.involutive).trans (execPerm rest)

private theorem execPerm_apply {q : ℕ} (code : List (Toggle (Fin q))) (x : Bits q) :
    execPerm code x = execute code x := by
  induction code generalizing x with
  | nil => rfl
  | cons g rest ih => exact ih (g.apply x)

private theorem lower_column {q : ℕ} (g : Toggle (Fin q)) :
    (lowerToggle g).denote.val =
      column ((basis q).permCongr (Function.Involutive.toPerm g.apply g.involutive)) (fun _ => 1) := by
  ext i j : 1
  obtain ⟨after,rfl⟩ := (basis q).surjective i
  obtain ⟨before,rfl⟩ := (basis q).surjective j
  rw [lower_entry]
  simp [column,Equiv.permCongr_apply,Function.Involutive.toPerm]

theorem reversibleWord_exact {q : ℕ} (code : List (Toggle (Fin q))) :
    run (reversibleWord code) = column ((basis q).permCongr (execPerm code)) (fun _ => 1) := by
  induction code with
  | nil =>
    change (1 : Operator (2^q)) = column ((basis q).permCongr (Equiv.refl _)) (fun _ => 1)
    rw [← column_one]
    congr 1
    funext i
    simp
  | cons g rest ih =>
    change run (reversibleWord rest) * step (stepOf (lowerToggle g)) = _
    rw [ih,step_forward,lower_column,column_mul]
    congr 1
    · funext i
      simp [execPerm,Equiv.permCongr_apply]
    · funext i
      simp

private theorem conjugate_phase {w : ℕ} (e : Equiv.Perm (Fin w)) (predicate : Fin w → Bool) :
    (column e (fun _ => 1))ᴴ * (logicalPhase predicate * column e (fun _ => 1)) =
      logicalPhase (predicate ∘ e) := by
  rw [logicalPhase_diagonal,logicalPhase_diagonal,← column_diagonal,← column_diagonal,
    column_adjoint,column_mul,column_mul]
  simp [Function.comp_def]
  rfl

theorem computePhase_exact {q : ℕ} (code : List (Toggle (Fin q))) (flag : Fin q) :
    run (computePhase (reversibleWord code) flag) =
      logicalPhase (fun i => execute code ((basis q).symm i) flag) := by
  simp only [computePhase,run_append,run_backward,mark_exact,reversibleWord_exact]
  rw [conjugate_phase]
  congr 1
  funext i
  simp [Equiv.permCongr_apply,execPerm_apply]

/-- Phase on the conjunction of the controls on the clean-flag subspace.
The spare may be dirty and is restored by the reversible word. -/
def conjunction {q : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) : WireWord q :=
  computePhase (reversibleWord (borrowed controls flag spare separate)) flag

def conjunctionRaw {q : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) : List RawStep :=
  computeRaw (borrowed controls flag spare separate) flag

@[simp] theorem decode_conjunctionRaw {q : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) :
    (conjunctionRaw controls flag spare separate).mapM (decodeStep q) =
      some (conjunction controls flag spare separate) := decode_computeRaw ..

theorem conjunction_length {q : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) :
    (conjunction controls flag spare separate).length ≤ 2*(controls.length+1)^3+2 := by
  rw [conjunction,computePhase_length,reversibleWord_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (borrowed_length_le controls flag spare separate)) _

theorem conjunction_intertwines {q d : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) (E : Matrix (Fin (2^q)) (Fin d) ℂ)
    (logical : Fin d → Bool)
    (clean : ∀ i j, E i j ≠ 0 → (basis q).symm i flag = false)
    (select : Carries E (fun i => controls.all ((basis q).symm i)) logical) :
    run (conjunction controls flag spare separate) * E = E * logicalPhase logical := by
  rw [conjunction,computePhase_exact]
  apply logicalPhase_intertwines E _ logical
  intro i j supported
  change execute (borrowed controls flag spare separate) ((basis q).symm i) flag = logical j
  rw [borrowed_correct,update_at,clean i j supported]
  simpa using select i j supported

open private OwfCommit.SZKPhaseReflection.not_all_aux from OwfCommit.Simulation.Implementation.PhaseReflection

/-- Test that every nominated workspace bit is zero. Initialization is
needed only for the flag; the spare and other spectator bits are untouched. -/
def zeroWorkspace {q : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) : WireWord q :=
  computePhase (reversibleWord (controls.map xToggle ++ borrowed controls flag spare separate)) flag

def zeroWorkspaceRaw {q : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) : List RawStep :=
  computeRaw (controls.map xToggle ++ borrowed controls flag spare separate) flag

@[simp] theorem decode_zeroWorkspaceRaw {q : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) :
    (zeroWorkspaceRaw controls flag spare separate).mapM (decodeStep q) =
      some (zeroWorkspace controls flag spare separate) := decode_computeRaw ..

theorem zeroWorkspace_length {q : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) :
    (zeroWorkspace controls flag spare separate).length ≤ 2*(controls.length+(controls.length+1)^3)+2 := by
  rw [zeroWorkspace,computePhase_length,reversibleWord_length,List.length_append,List.length_map]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
    (borrowed_length_le controls flag spare separate) _)) _

theorem zeroWorkspace_intertwines {q d : ℕ} (controls : List (Fin q)) (flag spare : Fin q)
    (separate : (flag::spare::controls).Nodup) (E : Matrix (Fin (2^q)) (Fin d) ℂ)
    (logical : Fin d → Bool)
    (clean : ∀ i j, E i j ≠ 0 → (basis q).symm i flag = false)
    (select : Carries E (fun i => controls.all (fun k => !(basis q).symm i k)) logical) :
    run (zeroWorkspace controls flag spare separate) * E = E * logicalPhase logical := by
  rw [zeroWorkspace,computePhase_exact]
  apply logicalPhase_intertwines E _ logical
  intro i j supported
  let x := (basis q).symm i
  let y := execute (controls.map xToggle) x
  have distinct := List.nodup_cons.mp separate
  have flips (k : Fin q) : y k = if k ∈ controls then !x k else x k :=
    OwfCommit.SZKPhaseReflection.not_all_aux xToggle
      (fun _ _ => by simp [xToggle,Toggle.apply,SZKPhaseToggle.update]) controls
        (List.nodup_cons.mp distinct.2).2 x k
  have untouched : y flag = false := by
    rw [flips,ite_eq_right (fun h => distinct.1 (List.mem_cons_of_mem _ h))]
    exact clean i j supported
  have all : controls.all y = controls.all (fun k => !x k) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact forall_congr' fun k => forall_congr' fun hk => by rw [flips,ite_eq_left hk]
  change execute (controls.map xToggle ++ borrowed controls flag spare separate) x flag = logical j
  rw [execute_append,borrowed_correct,update_at]
  change xor (y flag) (controls.all y) = logical j
  rw [untouched,all]
  simpa using select i j supported

end
end OwfCommit.FiniteFlagPhase
