import OwfCommit.Arguments.Permutations.PermutationGateWord

/-! Addressed reversible gates and multi-controlled NOT with one borrowed wire. -/
namespace OwfCommit.SZKPhaseToggle

structure Toggle (Wire : Type) where
  controls : List Wire
  target : Wire
  arity : controls.length ≤ 2
  distinct : target ∉ controls

variable {Wire : Type} [DecidableEq Wire]

def update (controls : List Wire) (target : Wire) (state : Wire → Bool) : Wire → Bool :=
  Function.update state target (xor (state target) (controls.all state))

def Toggle.apply (gate : Toggle Wire) (state : Wire → Bool) : Wire → Bool :=
  update gate.controls gate.target state

def execute (code : List (Toggle Wire)) (state : Wire → Bool) : Wire → Bool :=
  code.foldl (fun state gate => gate.apply state) state

@[simp] theorem execute_append (first second : List (Toggle Wire)) (state : Wire → Bool) :
    execute (first ++ second) state = execute second (execute first state) := by
  simp only [execute, List.foldl_append]

@[simp] theorem update_at (controls : List Wire) (target : Wire) (state : Wire → Bool) :
    update controls target state target = xor (state target) (controls.all state) :=
  Function.update_self _ _ _

theorem update_other (controls : List Wire) (target : Wire) (state : Wire → Bool)
    {i : Wire} (ne : i ≠ target) : update controls target state i = state i :=
  Function.update_of_ne ne _ _

private theorem all_update_other (l c : List Wire) (a : Wire) (s : Wire → Bool) (h : a ∉ l) :
    l.all (update c a s) = l.all s := by
  induction l with
  | nil => rfl
  | cons x tail ih =>
    have nx : x ≠ a := fun eq => h (eq ▸ List.mem_cons_self)
    have nt : a ∉ tail := fun mem => h (List.mem_cons_of_mem _ mem)
    simp only [List.all_cons, update_other c a s nx, ih nt]

theorem Toggle.involutive (gate : Toggle Wire) : Function.Involutive gate.apply := by
  intro state
  funext i
  by_cases E : i = gate.target
  · subst i
    simp only [Toggle.apply, update_at, all_update_other _ _ _ _ gate.distinct,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [Toggle.apply, update_other _ _ _ E]

private structure Split (controls : List Wire) (target spare : Wire) where
  left : List Wire
  right : List Wire
  bridge : Wire
  join : left ++ right = controls
  first : (spare :: target :: left).Nodup
  second : (target :: bridge :: spare :: right).Nodup
  left_len : left.length = controls.length / 2 + 1
  right_len : right.length + left.length = controls.length

private def partition (controls : List Wire) (target spare : Wire)
    (distinct : (target :: spare :: controls).Nodup) (large : ¬ controls.length ≤ 2) :
    Split controls target spare := by
  let n := controls.length / 2 + 1
  let left := controls.take n
  let right := controls.drop n
  have join : left ++ right = controls := List.take_append_drop n controls
  have left_len : left.length = n := by
    simp only [left, List.length_take]
    exact Nat.min_eq_left (by dsimp [n]; omega)
  have right_len : right.length + left.length = controls.length := by
    have len := congrArg List.length join
    simp only [List.length_append] at len
    omega
  have left_nonempty : left ≠ [] := by
    intro empty
    simp [empty, n] at left_len
  let bridge := left.head left_nonempty
  have bridge_left : bridge ∈ left := List.head_mem left_nonempty
  have ground := List.nodup_cons.mp distinct
  have middle := List.nodup_cons.mp ground.2
  have target_spare : target ≠ spare := by
    intro same
    apply ground.1
    exact List.mem_cons.mpr (.inl same)
  have target_controls : target ∉ controls := by
    intro h
    exact ground.1 (List.mem_cons_of_mem _ h)
  have separate := List.nodup_append.mp (join.symm ▸ middle.2 : (left ++ right).Nodup)
  have omitLeft {a : Wire} (h : a ∉ controls) : a ∉ left := by
    intro mem
    exact h (join ▸ List.mem_append_left _ mem)
  have omitRight {a : Wire} (h : a ∉ controls) : a ∉ right := by
    intro mem
    exact h (join ▸ List.mem_append_right _ mem)
  have bridge_controls : bridge ∈ controls := join ▸ List.mem_append_left _ bridge_left
  have bridge_target : bridge ≠ target := by
    intro same
    exact target_controls (same ▸ bridge_controls)
  have bridge_spare : bridge ≠ spare := by
    intro same
    exact middle.1 (same ▸ bridge_controls)
  have bridge_right : bridge ∉ right := by
    intro mem
    exact separate.2.2 bridge bridge_left bridge mem rfl
  refine ⟨left, right, bridge, join, ?_, ?_, left_len, right_len⟩
  · exact List.nodup_cons.mpr
      ⟨by simp [target_spare.symm, omitLeft middle.1],
        List.nodup_cons.mpr ⟨omitLeft target_controls, separate.1⟩⟩
  · exact List.nodup_cons.mpr
      ⟨by simp [bridge_target.symm, target_spare, omitRight target_controls],
        List.nodup_cons.mpr ⟨by simp [bridge_spare, bridge_right],
          List.nodup_cons.mpr ⟨omitRight middle.1, separate.2.1⟩⟩⟩

/-- Four blocks restore the borrowed bit for either of its input values.
Each recursive call acts on strictly fewer controls. -/
def borrowed (controls : List Wire) (target spare : Wire)
    (distinct : (target :: spare :: controls).Nodup) : List (Toggle Wire) :=
  if small : controls.length ≤ 2 then
    [⟨controls, target, small, fun h => (List.nodup_cons.mp distinct).1 (List.mem_cons_of_mem _ h)⟩]
  else
    let parts := partition controls target spare distinct small
    let first := borrowed parts.left spare target parts.first
    let second := borrowed (spare :: parts.right) target parts.bridge parts.second
    first ++ second ++ first ++ second
termination_by controls.length
decreasing_by
  all_goals
    have left := parts.left_len
    have right := parts.right_len
    first | change parts.left.length < controls.length | change parts.right.length+1 < controls.length
    omega

private theorem pair_updates (left right : List Wire) (target spare : Wire) (state : Wire → Bool)
    (separate : target ≠ spare) (left_target : target ∉ left) (left_spare : spare ∉ left)
    (right_target : target ∉ right) (right_spare : spare ∉ right) :
    update (spare :: right) target (update left spare
      (update (spare :: right) target (update left spare state))) =
      update (left ++ right) target state := by
  let s₁ := update left spare state
  let s₂ := update (spare :: right) target s₁
  let s₃ := update left spare s₂
  have left₀ : left.all s₂ = left.all state := by
    simp only [s₂, s₁, all_update_other _ _ _ _ left_target, all_update_other _ _ _ _ left_spare]
  have right₀ : right.all s₁ = right.all state := all_update_other _ _ _ _ right_spare
  have right₃ : right.all s₃ = right.all state := by
    simp only [s₃, s₂, all_update_other _ _ _ _ right_spare,
      all_update_other _ _ _ _ right_target, right₀]
  have spare₃ : s₃ spare = state spare := by
    change update left spare s₂ spare = _
    rw [update_at, left₀]
    have s₂spare : s₂ spare = s₁ spare := update_other _ _ _ separate.symm
    rw [s₂spare]
    simp only [s₁, update_at, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have target₃ : s₃ target =
      xor (state target) ((xor (state spare) (left.all state)) && right.all state) := by
    change update left spare s₂ target = _
    rw [update_other _ _ _ separate]
    change update (spare :: right) target s₁ target = _
    rw [update_at, List.all_cons, right₀]
    simp only [s₁, update_at, update_other _ _ _ separate]
  funext i
  by_cases same : i = target
  · subst i
    change update (spare :: right) target s₃ target = _
    rw [update_at, List.all_cons, right₃, target₃, spare₃, update_at, List.all_append]
    cases state target <;> cases state spare <;> cases left.all state <;> cases right.all state <;> rfl
  · change update (spare :: right) target s₃ i = _
    simp only [update_other _ _ _ same]
    by_cases equal : i = spare
    · subst i
      exact spare₃
    · simp only [s₃, s₂, s₁, update_other _ _ _ same, update_other _ _ _ equal]

/-- The workspace may arrive in an arbitrary basis state. Every wire except
the target, including the borrowed wire, is returned unchanged. -/
theorem borrowed_correct (controls : List Wire) (target spare : Wire)
    (distinct : (target :: spare :: controls).Nodup) (state : Wire → Bool) :
    execute (borrowed controls target spare distinct) state = update controls target state := by
  rw [borrowed]
  split
  · rfl
  rename_i large
  dsimp only
  let parts := partition controls target spare distinct large
  change execute (borrowed parts.left spare target parts.first ++
    borrowed (spare :: parts.right) target parts.bridge parts.second ++
    borrowed parts.left spare target parts.first ++
    borrowed (spare :: parts.right) target parts.bridge parts.second) state = _
  simp only [execute_append]
  rw [borrowed_correct parts.left, borrowed_correct (spare :: parts.right),
    borrowed_correct parts.left, borrowed_correct (spare :: parts.right)]
  have first := List.nodup_cons.mp parts.first
  have second := List.nodup_cons.mp parts.second
  have spare_right := List.nodup_cons.mp (List.nodup_cons.mp second.2).2
  refine (pair_updates parts.left parts.right target spare state ?_ ?_ ?_ ?_ spare_right.1).trans
    (congrArg (fun c => update c target state) parts.join)
  · exact fun eq => second.1 (by simp [eq])
  · exact (List.nodup_cons.mp first.2).1
  · exact fun h => first.1 (List.mem_cons_of_mem _ h)
  · exact fun h => second.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
termination_by controls.length
decreasing_by
  all_goals
    have left := parts.left_len
    have right := parts.right_len
    first | change parts.left.length < controls.length | change parts.right.length+1 < controls.length
    omega

private theorem cube_split (a b : ℕ) (a_le : a ≤ 2*b) (b_le : b ≤ 2*a) :
    2*a^3 + 2*b^3 ≤ (a+b)^3 := by
  have aa : a*a ≤ 2*(a*b) := by
    calc
      a*a ≤ a*(2*b) := Nat.mul_le_mul_left a a_le
      _ = _ := by ring
  have bb : b*b ≤ 2*(a*b) := by
    calc
      b*b ≤ b*(2*a) := Nat.mul_le_mul_left b b_le
      _ = _ := by ring
  have mixed : a*a+b*b ≤ 4*(a*b) := by omega
  have factored := Nat.mul_le_mul_right (a+b) mixed
  calc
    _ = a^3 + b^3 + (a*a+b*b)*(a+b) - (a*a*b + a*b*b) := by
      apply (Nat.sub_eq_of_eq_add ?_).symm
      ring
    _ ≤ a^3 + b^3 + (4*(a*b))*(a+b) - (a*a*b + a*b*b) := by
      exact Nat.sub_le_sub_right (Nat.add_le_add_left factored _) _
    _ = _ := by
      apply Nat.sub_eq_of_eq_add
      ring

omit [DecidableEq Wire] in
private theorem borrowed_length_tight (controls : List Wire) (target spare : Wire)
    (distinct : (target :: spare :: controls).Nodup) (two : 2 ≤ controls.length) :
    (borrowed controls target spare distinct).length ≤ (controls.length-1)^3 := by
  rw [borrowed]
  split
  · rename_i small
    have n : controls.length = 2 := by omega
    simp [n]
  rename_i large
  dsimp only
  let parts := partition controls target spare distinct large
  change (borrowed parts.left spare target parts.first ++
    borrowed (spare :: parts.right) target parts.bridge parts.second ++
    borrowed parts.left spare target parts.first ++
    borrowed (spare :: parts.right) target parts.bridge parts.second).length ≤ _
  have left := parts.left_len
  have right := parts.right_len
  have rec₁ := borrowed_length_tight _ _ _ parts.first (by omega)
  have rec₂ := borrowed_length_tight _ _ _ parts.second (by simp only [List.length_cons]; omega)
  simp only [List.length_cons, Nat.add_sub_cancel] at rec₂
  have a_le : parts.left.length-1 ≤ 2*parts.right.length := by omega
  have b_le : parts.right.length ≤ 2*(parts.left.length-1) := by omega
  have together : (parts.left.length-1)+parts.right.length = controls.length-1 := by omega
  have cubes := cube_split _ _ a_le b_le
  rw [together] at cubes
  simp only [List.length_append]
  omega
termination_by controls.length
decreasing_by
  all_goals
    first | change parts.left.length < controls.length | change parts.right.length+1 < controls.length
    omega

omit [DecidableEq Wire] in
theorem borrowed_length_le (controls : List Wire) (target spare : Wire)
    (distinct : (target :: spare :: controls).Nodup) :
    (borrowed controls target spare distinct).length ≤ (controls.length+1)^3 := by
  by_cases two : 2 ≤ controls.length
  · exact (borrowed_length_tight _ _ _ distinct two).trans (Nat.pow_le_pow_left (by omega) 3)
  · rw [borrowed, dite_eq_left (by omega : controls.length ≤ 2)]
    exact Nat.pow_le_pow_left (Nat.succ_pos controls.length) 3

end OwfCommit.SZKPhaseToggle
