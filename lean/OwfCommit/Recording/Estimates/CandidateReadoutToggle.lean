import OwfCommit.Binding.FiniteFlagPhase

/-! An explicit table writes its selected label through elementary reversible
toggles. The other prefix wires can be borrowed in either state. -/
namespace OwfCommit.CandidateReadoutToggle

open SZKPhaseToggle FiniteGateSet

open private OwfCommit.SZKPhaseReflection.not_all_aux from OwfCommit.Simulation.Implementation.PhaseReflection

def outputWire {out : ℕ} (e : ℕ) (i : Fin out) : Fin (out+e) := Fin.castAdd e i
def environmentWire {e : ℕ} (out : ℕ) (i : Fin e) : Fin (out+e) := Fin.natAdd out i
def environment {out e : ℕ} (x : Bits (out+e)) : Bits e := fun i => x (environmentWire out i)

private theorem output_injective (out e : ℕ) : Function.Injective (outputWire (out := out) e) := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin (out+e) => k.val) h)

private theorem environment_injective (out e : ℕ) : Function.Injective (environmentWire (e := e) out) := by
  intro i j h
  have v := congrArg Fin.val h
  change out+i.val = out+j.val at v
  exact Fin.ext (Nat.add_left_cancel v)

private theorem distinct_wires {out e : ℕ} (i : Fin out) (j : Fin e) :
    outputWire e i ≠ environmentWire out j := by
  intro h
  have v := congrArg Fin.val h
  change i.val = out+j.val at v
  omega

private def spare {out : ℕ} (two : 2 ≤ out) (i : Fin out) : Fin out :=
  if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem spare_ne {out : ℕ} (two : 2 ≤ out) (i : Fin out) : i ≠ spare two i := by
  intro eq
  have v := congrArg Fin.val eq
  by_cases h : i.val = 0 <;> simp [spare, h] at v

private def controls (out e : ℕ) : List (Fin (out+e)) :=
  (List.finRange e).map (environmentWire out)

private theorem controls_nodup {out e : ℕ} (two : 2 ≤ out) (i : Fin out) :
    (outputWire e i :: outputWire e (spare two i) :: controls out e).Nodup := by
  have omitted (j : Fin out) : outputWire e j ∉ controls out e := by
    intro mem
    obtain ⟨k, _, eq⟩ := List.mem_map.mp mem
    exact distinct_wires j k eq.symm
  apply List.nodup_cons.mpr
  refine ⟨?_, List.nodup_cons.mpr ⟨omitted (spare two i), ?_⟩⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨fun h => spare_ne two i (output_injective out e h), omitted i⟩
  · exact (List.nodup_finRange e).map (environment_injective out e)

private def negative {out e : ℕ} (pattern : Bits e) : List (Fin (out+e)) :=
  ((List.finRange e).filter (fun i => !(pattern i))).map (environmentWire out)

private theorem negative_at {out e : ℕ} (pattern : Bits e) (j : Fin e) :
    environmentWire out j ∈ negative pattern ↔ pattern j = false := by
  simp only [negative, List.mem_map, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
    (environment_injective out e).eq_iff]
  exact ⟨fun ⟨i,h,eq⟩ => eq ▸ h, fun h => ⟨j,h,rfl⟩⟩

private theorem output_not_negative {out e : ℕ} (pattern : Bits e) (i : Fin out) :
    outputWire e i ∉ negative pattern := by
  intro mem
  obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
  exact distinct_wires i j eq.symm

private theorem negative_correct {out e : ℕ} (pattern : Bits e) (x : Bits (out+e)) (j : Fin (out+e)) :
    execute ((negative pattern).map xToggle) x j = if j ∈ negative pattern then !(x j) else x j := by
  apply OwfCommit.SZKPhaseReflection.not_all_aux
  · intro i s
    simp [xToggle, Toggle.apply, update]
  · exact ((List.nodup_finRange e).filter _).map (environment_injective out e)

private theorem controls_match {out e : ℕ} (pattern : Bits e) (x : Bits (out+e)) :
    (controls out e).all (execute ((negative pattern).map xToggle) x) = decide (environment x = pattern) := by
  have bit (j : Fin e) : execute ((negative pattern).map xToggle) x (environmentWire out j) = true ↔
      environment x j = pattern j := by
    change execute ((negative pattern).map xToggle) x (environmentWire out j) = true ↔
      x (environmentWire out j) = pattern j
    rw [negative_correct, if_congr (negative_at pattern j) rfl rfl]
    cases pattern j <;> simp
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro every
    funext j
    exact (bit j).mp (every _ (List.mem_map.mpr ⟨j, by simp, rfl⟩))
  · intro eq k mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact (bit j).mpr (congrFun eq j)

/-- Invert precisely the zero controls, run the borrowed-wire controlled
NOT, and restore the zero controls. -/
def selected {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (i : Fin out) :
    List (Toggle (Fin (out+e))) :=
  let neg := (negative pattern).map xToggle
  neg ++ borrowed (controls out e) (outputWire e i) (outputWire e (spare two i)) (controls_nodup two i) ++ neg

theorem selected_correct {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (i : Fin out) (x : Bits (out+e)) :
    execute (selected two pattern i) x =
      Function.update x (outputWire e i) (xor (x (outputWire e i)) (decide (environment x = pattern))) := by
  simp only [selected, execute_append, borrowed_correct]
  funext j
  by_cases eq : j = outputWire e i
  · subst j
    rw [negative_correct, ite_eq_right (output_not_negative pattern i), update_at,
      negative_correct, ite_eq_right (output_not_negative pattern i), controls_match, Function.update_self]
  · rw [negative_correct, update_other _ _ _ eq, negative_correct, Function.update_of_ne eq]
    by_cases h : j ∈ negative pattern <;> simp [h]

theorem selected_length {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (i : Fin out) :
    (selected two pattern i).length ≤ 2*e+(e+1)^3 := by
  have neg : (negative (out := out) pattern).length ≤ e := by
    simpa [negative] using (List.length_filter_le (p := fun i => !(pattern i)) (l := List.finRange e))
  have mid := borrowed_length_le (controls out e) (outputWire e i) (outputWire e (spare two i))
    (controls_nodup (e := e) two i)
  have count : (controls out e).length = e := by simp [controls]
  rw [count] at mid
  simp only [selected, List.length_append, List.length_map]
  omega

private def selectedBit {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (mask : Bits out) (i : Fin out) :
    List (Toggle (Fin (out+e))) :=
  if mask i then selected two pattern i else []

private theorem selectedBit_at {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (mask : Bits out)
    (i : Fin out) (x : Bits (out+e)) :
    execute (selectedBit two pattern mask i) x (outputWire e i) =
      xor (x (outputWire e i)) (mask i && decide (environment x = pattern)) := by
  cases hi : mask i
  · simp [selectedBit, hi, execute]
  · simp [selectedBit, hi, selected_correct]

private theorem selectedBit_other {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (mask : Bits out)
    (i : Fin out) (x : Bits (out+e)) {j : Fin (out+e)} (ne : j ≠ outputWire e i) :
    execute (selectedBit two pattern mask i) x j = x j := by
  cases hi : mask i
  · simp [selectedBit, hi, execute]
  · simp [selectedBit, hi, selected_correct, Function.update_of_ne ne]

private theorem selectedBit_env {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (mask : Bits out)
    (i : Fin out) (x : Bits (out+e)) : environment (execute (selectedBit two pattern mask i) x) = environment x := by
  funext j
  exact selectedBit_other two pattern mask i x (distinct_wires i j).symm

/-- Write one row of the table by visiting the output wires in order. -/
def row {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (mask : Bits out) : List (Toggle (Fin (out+e))) :=
  (List.finRange out).flatMap (selectedBit two pattern mask)

theorem row_environment {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (mask : Bits out) (x : Bits (out+e)) :
    environment (execute (row two pattern mask) x) = environment x := by
  unfold row
  generalize List.finRange out = indices
  induction indices generalizing x with
  | nil => rfl
  | cons i tail ih => rw [List.flatMap_cons, execute_append, ih, selectedBit_env]

private theorem row_output_aux {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (mask : Bits out)
    (indices : List (Fin out)) (distinct : indices.Nodup) (x : Bits (out+e)) (i : Fin out) :
    execute (indices.flatMap (selectedBit two pattern mask)) x (outputWire e i) =
      xor (x (outputWire e i)) (if i ∈ indices then mask i && decide (environment x = pattern) else false) := by
  induction indices generalizing x with
  | nil => simp [execute]
  | cons j tail ih =>
    rw [List.flatMap_cons, execute_append, ih distinct.of_cons, selectedBit_env]
    by_cases eq : i = j
    · subst j
      simp [(List.nodup_cons.mp distinct).1, selectedBit_at]
    · rw [selectedBit_other _ _ _ _ _ (fun h => eq (output_injective out e h))]
      simp [List.mem_cons, eq]

theorem row_output {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (mask : Bits out) (x : Bits (out+e))
    (i : Fin out) : execute (row two pattern mask) x (outputWire e i) =
      xor (x (outputWire e i)) (mask i && decide (environment x = pattern)) := by
  simpa [row] using row_output_aux two pattern mask (List.finRange out) (List.nodup_finRange out) x i

theorem row_length {out e : ℕ} (two : 2 ≤ out) (pattern : Bits e) (mask : Bits out) :
    (row two pattern mask).length ≤ out*(2*e+(e+1)^3) := by
  rw [row, List.length_flatMap]
  have each (i : Fin out) : (selectedBit two pattern mask i).length ≤ 2*e+(e+1)^3 := by
    unfold selectedBit
    split
    · exact selected_length _ _ _
    · exact Nat.zero_le _
  simpa using List.sum_le_sum (l := List.finRange out) (fun i _ => each i)

def selectedMask {out e : ℕ} (rows : List (Bits e × Bits out)) (env : Bits e) (i : Fin out) : Bool :=
  match rows with
  | [] => false
  | (pattern,mask)::tail => xor (mask i && decide (env = pattern)) (selectedMask tail env i)

/-- Visit the supplied finite table. Repeated keys apply the XOR of their masks. -/
def word {out e : ℕ} (two : 2 ≤ out) (rows : List (Bits e × Bits out)) : List (Toggle (Fin (out+e))) :=
  rows.flatMap fun (pattern,mask) => row two pattern mask

theorem word_environment {out e : ℕ} (two : 2 ≤ out) (rows : List (Bits e × Bits out)) (x : Bits (out+e)) :
    environment (execute (word two rows) x) = environment x := by
  induction rows generalizing x with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨pattern,mask⟩ := p
    change environment (execute (row two pattern mask ++ word two tail) x) = environment x
    rw [execute_append, ih, row_environment]

theorem word_output {out e : ℕ} (two : 2 ≤ out) (rows : List (Bits e × Bits out)) (x : Bits (out+e)) (i : Fin out) :
    execute (word two rows) x (outputWire e i) = xor (x (outputWire e i)) (selectedMask rows (environment x) i) := by
  induction rows generalizing x with
  | nil => simp [word, selectedMask, execute]
  | cons p tail ih =>
    obtain ⟨pattern,mask⟩ := p
    change execute (row two pattern mask ++ word two tail) x (outputWire e i) = _
    rw [execute_append, ih, row_output, row_environment, selectedMask, Bool.xor_assoc]

theorem word_length {out e : ℕ} (two : 2 ≤ out) (rows : List (Bits e × Bits out)) :
    (word two rows).length ≤ rows.length*out*(2*e+(e+1)^3) := by
  rw [word, List.length_flatMap, Nat.mul_assoc]
  simpa using List.sum_le_sum (l := rows) (fun p _ => row_length two p.1 p.2)

end OwfCommit.CandidateReadoutToggle
