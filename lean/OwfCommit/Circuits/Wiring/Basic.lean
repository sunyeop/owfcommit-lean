import OwfCommit.Circuits.Gates.PhysicalGateSupport

/-! Injective wiring of literal finite-alphabet words, including spectator qubits. -/
namespace OwfCommit.CircuitWiring

open Matrix SimulatorCost FiniteGateSet
open PhysicalGateSupport (target stepBlockCheck blockCheck_low)
open scoped Classical Kronecker

set_option quotPrecheck false
set_option maxHeartbeats 650000

variable {k n : ℕ} (e : Fin k ↪ Fin n)

/-- An embedding keeps the distinct operands of a controlled gate distinct. -/
def renameLocal : Local k → Local n
  | .h i => .h (e i)
  | .t i => .t (e i)
  | .x i => .x (e i)
  | .cnot c i ci => .cnot (e c) (e i) (e.injective.ne ci)
  | .toffoli a b i ab ai bi => .toffoli (e a) (e b) (e i)
      (e.injective.ne ab) (e.injective.ne ai) (e.injective.ne bi)

def renameStep (s : Step gates (2^k)) : Step gates (2^n) :=
  stepOf (renameLocal e (Nat.pow_right_injective Nat.one_lt_two s.1.dim ▸ s.1.command)) s.2

@[simp] theorem renameStep_stepOf (g : Local k) (b : Bool) :
    renameStep e (stepOf g b) = stepOf (renameLocal e g) b := rfl

/-- Place a word on the selected wires without any auxiliary gates. -/
def rename (w : List (Step gates (2^k))) : List (Step gates (2^n)) :=
  w.map (renameStep e)

@[simp] theorem length_rename (w : List (Step gates (2^k))) :
    (rename e w).length = w.length := List.length_map _

theorem blockCheck_rename (w : List (Step gates (2^k))) {d t : ℕ}
    (low : ∀ i, n - (e i).val ≤ t) :
    (rename e w).all (stepBlockCheck (d * 2^t)) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨⟨⟨q,dim,g⟩,inv⟩,_,rfl⟩ := List.mem_map.mp hs
  obtain rfl : q = k := Nat.pow_right_injective Nat.one_lt_two dim
  apply blockCheck_low (renameLocal e g)
  intro j hj
  cases g <;> simp only [target,renameLocal,Option.some.injEq] at hj
  all_goals first | contradiction | subst j; apply low

/-- In particular the two high wires can hold a protected physical register. -/
theorem blockCheck_two (w : List (Step gates (2^k))) {d : ℕ}
    (avoid : ∀ i, 2 ≤ (e i).val) :
    (rename e w).all (stepBlockCheck (d * 2^(n-2))) = true :=
  blockCheck_rename e w (fun i => Nat.sub_le_sub_left (avoid i) n)

noncomputable section

/-- Bits on the complement of the selected addresses. -/
abbrev Spectators := {i : Fin n // i ∉ Set.range e} → Bool

def rest (x : Bits n) : Spectators e := fun i => x i.val

theorem rest_eq (y x : Bits n) :
    rest e y = rest e x ↔ ∀ i, i ∉ Set.range e → y i = x i :=
  ⟨fun eq i hi => congrFun eq ⟨i,hi⟩, fun eq => funext fun i => eq i.val i.property⟩

/-- Reindex the physical register by logical bits and the complement. -/
def splitBits : Bits n ≃ Bits k × Spectators e where
  toFun x := (x ∘ e, rest e x)
  invFun p i := if h : i ∈ Set.range e then p.1 h.choose else p.2 ⟨i,h⟩
  left_inv x := by
    funext i
    change (if h : i ∈ Set.range e then x (e h.choose) else x i) = x i
    split
    · rename_i h
      rw [h.choose_spec]
    · rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      have h : e i ∈ Set.range e := ⟨i,rfl⟩
      change (if h : e i ∈ Set.range e then p.1 h.choose else p.2 ⟨e i,h⟩) = p.1 i
      rw [dite_eq_left h, e.injective h.choose_spec]
    · funext i
      exact dite_eq_right i.property

private theorem split_eq (y x : Bits n) :
    y = x ↔ rest e y = rest e x ∧ y ∘ e = x ∘ e := by
  rw [← (splitBits e).injective.eq_iff, Prod.ext_iff, and_comm]
  rfl

private theorem split_update (y x : Bits n) (i : Fin k) (b : Bool) :
    y = Function.update x (e i) b ↔
      rest e y = rest e x ∧ y ∘ e = Function.update (x ∘ e) i b := by
  have outside : rest e (Function.update x (e i) b) = rest e x := by
    funext j
    exact Function.update_of_ne (fun eq => j.property ⟨i,eq.symm⟩) _ _
  have inside : Function.update x (e i) b ∘ e = Function.update (x ∘ e) i b := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp only [Function.comp_apply, Function.update_of_ne h, Function.update_of_ne (e.injective.ne h)]
  rw [split_eq, outside, inside]

private theorem split_spectators (y x : Bits n) (i : Fin k) :
    (∀ j : Fin n, j ≠ e i → y j = x j) ↔
      rest e y = rest e x ∧ ∀ j : Fin k, j ≠ i → y (e j) = x (e j) := by
  constructor
  · intro h
    exact ⟨funext fun j => h _ (fun eq => j.property ⟨i,eq.symm⟩),
      fun j ne => h _ (e.injective.ne ne)⟩
  · rintro ⟨outside,inside⟩ j ne
    by_cases h : j ∈ Set.range e
    · obtain ⟨m,rfl⟩ := h
      exact inside m (fun eq => ne (congrArg e eq))
    · exact (rest_eq e y x).mp outside j h

private theorem local_entry (g : Local k) (y x : Bits n) :
    (renameLocal e g).denote.val (basis n y) (basis n x) =
      if rest e y = rest e x then g.denote.val (basis k (y ∘ e)) (basis k (x ∘ e)) else 0 := by
  cases g with
  | h i =>
    simp only [renameLocal, Local.denote, h_entry, Subtype.forall, split_spectators, Function.comp_apply]
    by_cases same : rest e y = rest e x <;> simp [same]
  | t i =>
    simp only [renameLocal, Local.denote, t_entry, split_eq e y x, tFactor, Function.comp_apply]
    by_cases same : rest e y = rest e x <;> simp [same]
  | x i =>
    simp only [renameLocal, x_entry, split_update e, Function.comp_apply]
    by_cases same : rest e y = rest e x <;> simp [same]
  | cnot c i ci =>
    simp only [renameLocal, cnot_entry, split_update e, Function.comp_apply]
    by_cases same : rest e y = rest e x <;> simp [same]
  | toffoli a b i ab ai bi =>
    simp only [renameLocal, toffoli_entry, split_update e, Function.comp_apply]
    by_cases same : rest e y = rest e x <;> simp [same]

private theorem step_entry (s : Step gates (2^k)) (y x : Bits n) :
    step (renameStep e s) (basis n y) (basis n x) =
      if rest e y = rest e x then step s (basis k (y ∘ e)) (basis k (x ∘ e)) else 0 := by
  obtain ⟨⟨q,dim,g⟩,inv⟩ := s
  obtain rfl : q = k := Nat.pow_right_injective Nat.one_lt_two dim
  change step (stepOf (renameLocal e g) inv) _ _ =
    if _ then step (stepOf g inv) _ _ else 0
  cases inv
  · exact local_entry e g y x
  · simp only [step_inverse, Matrix.conjTranspose_apply, local_entry]
    by_cases same : rest e y = rest e x <;> simp [same, eq_comm (a := rest e x)]

def coordinates : Fin (2^n) ≃ Fin (2^k) × Spectators e :=
  ((basis n).symm.trans (splitBits e)).trans (Equiv.prodCongr (basis k) (Equiv.refl _))

@[simp] theorem coordinates_basis (x : Bits n) :
    coordinates e (basis n x) = (basis k (x ∘ e),rest e x) := by
  simp [coordinates, splitBits]

/-- Tensor with the identity in the logical/complement ordering. -/
def extendMatrix (A : Operator (2^k)) : Operator (2^n) :=
  (A ⊗ₖ (1 : Matrix (Spectators e) (Spectators e) ℂ)).submatrix (coordinates e) (coordinates e)

theorem extendMatrix_entry (A : Operator (2^k)) (y x : Bits n) :
    extendMatrix e A (basis n y) (basis n x) =
      if rest e y = rest e x then A (basis k (y ∘ e)) (basis k (x ∘ e)) else 0 := by
  simp only [extendMatrix, Matrix.submatrix_apply, coordinates_basis]
  change A _ _ * (1 : Matrix (Spectators e) (Spectators e) ℂ) (rest e y) (rest e x) = _
  simp [Matrix.one_apply, mul_ite]

theorem step_rename (s : Step gates (2^k)) : step (renameStep e s) = extendMatrix e (step s) := by
  ext i j : 1
  obtain ⟨y,rfl⟩ := (basis n).surjective i
  obtain ⟨x,rfl⟩ := (basis n).surjective j
  rw [step_entry, extendMatrix_entry]

theorem run_rename_matrix (w : List (Step gates (2^k))) :
    run (rename e w) = extendMatrix e (run w) := by
  induction w with
  | nil =>
    change (1 : Operator (2^n)) = extendMatrix e 1
    rw [extendMatrix, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  | cons s w ih =>
    change run (rename e w) * step (renameStep e s) = extendMatrix e (run w * step s)
    rw [ih, step_rename, extendMatrix, extendMatrix, extendMatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem run_rename (w : List (Step gates (2^k))) (y x : Bits n) :
    run (rename e w) (basis n y) (basis n x) =
      if ∀ i, i ∉ Set.range e → y i = x i then run w (basis k (y ∘ e)) (basis k (x ∘ e)) else 0 := by
  simp only [run_rename_matrix, extendMatrix_entry, rest_eq]

end
end OwfCommit.CircuitWiring
