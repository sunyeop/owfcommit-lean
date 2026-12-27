import OwfCommit.Recording.Estimates.CandidateDilationFlag

/-! Append spectator wires to a literal fixed-alphabet gate word. Address
extension preserves the complete operator, including adjoints and phases. -/
namespace OwfCommit.CHVStartupWirePadding

open Matrix SimulatorCost TwoPhaseCommitment FiniteGateSet UniformInverter
open scoped Classical Kronecker
set_option quotPrecheck false
set_option maxHeartbeats 650000

open private OwfCommit.CandidateDilationFlag.split_append from OwfCommit.Recording.Estimates.CandidateDilationFlag

private theorem cast_ne {q : ℕ} (s : ℕ) {a b : Fin q} (ne : a ≠ b) :
    Fin.castAdd s a ≠ Fin.castAdd s b := fun eq => ne (Fin.ext (congrArg (fun j : Fin (q+s) => j.val) eq))

def padLocal {q : ℕ} (s : ℕ) : Local q → Local (q+s)
  | .h a => .h (Fin.castAdd s a)
  | .t a => .t (Fin.castAdd s a)
  | .x a => .x (Fin.castAdd s a)
  | .cnot a b ab => .cnot (Fin.castAdd s a) (Fin.castAdd s b) (cast_ne s ab)
  | .toffoli a b c ab ac bc => .toffoli (Fin.castAdd s a) (Fin.castAdd s b) (Fin.castAdd s c)
      (cast_ne s ab) (cast_ne s ac) (cast_ne s bc)

@[simp] theorem padLocal_raw {q : ℕ} (s : ℕ) (g : Local q) : (padLocal s g).raw = g.raw := by
  cases g <;> rfl

private def atWidth {q : ℕ} (g : Step gates (2^q)) : Local q :=
  Nat.pow_right_injective Nat.one_lt_two g.1.dim ▸ g.1.command

def padStep {q : ℕ} (s : ℕ) (g : Step gates (2^q)) : Step gates (2^(q+s)) :=
  stepOf (padLocal s (atWidth g)) g.2

@[simp] theorem padStep_inverse {q : ℕ} (s : ℕ) (g : Step gates (2^q)) : (padStep s g).2 = g.2 := rfl

@[simp] theorem padStep_raw {q : ℕ} (s : ℕ) (g : Step gates (2^q)) :
    GateStream.rawStep (padStep s g) = GateStream.rawStep g := by
  obtain ⟨⟨w,dim,g⟩,inverse⟩ := g
  have same : w = q := Nat.pow_right_injective Nat.one_lt_two dim
  subst w
  simp [padStep, atWidth, GateStream.rawStep, stepOf]

def padWord {q : ℕ} (s : ℕ) (l : List (Step gates (2^q))) : List (Step gates (2^(q+s))) :=
  l.map (padStep s)

@[simp] theorem padWord_length {q : ℕ} (s : ℕ) (l : List (Step gates (2^q))) :
    (padWord s l).length = l.length := List.length_map _

/-- Product coordinates in physical wire order, with the spectator as the suffix. -/
def pairBasis (q s : ℕ) : Fin (2^q) × Fin (2^s) ≃ Fin (2^(q+s)) :=
  ((Equiv.prodCongr (basis q).symm (basis s).symm).trans (splitTape q s).symm).trans (basis (q+s))

@[simp] theorem pairBasis_apply (q s : ℕ) (i : Fin (2^q)) (u : Fin (2^s)) :
    pairBasis q s (i,u) = basis (q+s) (Fin.append ((basis q).symm i) ((basis s).symm u)) := by
  change basis (q+s) ((splitTape q s).symm ((basis q).symm i,(basis s).symm u)) = _
  apply congrArg (fun x : Bits (q+s) => basis (q+s) x)
  apply (splitTape q s).injective
  rw [Equiv.apply_symm_apply, OwfCommit.CandidateDilationFlag.split_append]

private theorem separate {q s : ℕ} (i : Fin q) (j : Fin s) : Fin.natAdd q j ≠ Fin.castAdd s i := by
  intro eq
  have v := congrArg (fun k : Fin (q+s) => k.val) eq
  change q+j.val = i.val at v
  omega

private theorem append_eq {q s : ℕ} {a b : Bits q} {u v : Bits s} :
    Fin.append a u = Fin.append b v ↔ a = b ∧ u = v := by
  constructor
  · intro eq
    have h := congrArg (splitTape q s) eq
    rw [OwfCommit.CandidateDilationFlag.split_append, OwfCommit.CandidateDilationFlag.split_append] at h
    exact Prod.mk.inj h
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem append_update {q s : ℕ} (b : Bits q) (v : Bits s) (i : Fin q) (bit : Bool) :
    Function.update (Fin.append b v) (Fin.castAdd s i) bit = Fin.append (Function.update b i bit) v := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases eq : j = i
    · subst j
      simp only [Function.update_self, Fin.append_left]
    · rw [Function.update_of_ne (cast_ne s eq), Fin.append_left, Fin.append_left, Function.update_of_ne eq]
  · rw [Function.update_of_ne (separate i j), Fin.append_right, Fin.append_right]

private theorem append_spectators {q s : ℕ} (i : Fin q) (a b : Bits q) (u v : Bits s) :
    (∀ j : Fin (q+s), j ≠ Fin.castAdd s i → Fin.append a u j = Fin.append b v j) ↔
      (∀ j : Fin q, j ≠ i → a j = b j) ∧ u = v := by
  constructor
  · intro h
    refine ⟨fun j ne => ?_, funext fun j => ?_⟩
    · simpa only [Fin.append_left] using h (Fin.castAdd s j) (cast_ne s ne)
    · simpa only [Fin.append_right] using h (Fin.natAdd q j) (separate i j)
  · rintro ⟨front,rfl⟩ j
    refine Fin.addCases (fun k ne => ?_) (fun k _ => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      exact front k (fun eq => ne (congrArg (Fin.castAdd s) eq))
    · rw [Fin.append_right, Fin.append_right]

noncomputable section

private theorem local_entry {q s : ℕ} (g : Local q) (a b : Bits q) (u v : Bits s) :
    (padLocal s g).denote.val (basis (q+s) (Fin.append a u)) (basis (q+s) (Fin.append b v)) =
      if u = v then g.denote.val (basis q a) (basis q b) else 0 := by
  cases g with
  | h i =>
    simp only [padLocal, Local.denote, h_entry, Subtype.forall, append_spectators, Fin.append_left]
    by_cases same : u = v <;> simp [same]
  | t i =>
    simp only [padLocal, Local.denote, t_entry, append_eq, tFactor, Fin.append_left]
    by_cases same : u = v <;> simp [same]
  | x i =>
    simp only [padLocal, x_entry, Fin.append_left, append_update, append_eq]
    by_cases same : u = v <;> simp [same]
  | cnot a' i ai =>
    simp only [padLocal, cnot_entry, Fin.append_left, append_update, append_eq]
    by_cases same : u = v <;> simp [same]
  | toffoli a' b' i ab ai bi =>
    simp only [padLocal, toffoli_entry, Fin.append_left, append_update, append_eq]
    by_cases same : u = v <;> simp [same]

theorem step_pad_entry {q : ℕ} (s : ℕ) (g : Step gates (2^q)) (i j : Fin (2^q)) (u v : Fin (2^s)) :
    step (padStep s g) (pairBasis q s (i,u)) (pairBasis q s (j,v)) =
      if u = v then step g i j else 0 := by
  obtain ⟨⟨w,dim,g⟩,inverse⟩ := g
  have same : w = q := Nat.pow_right_injective Nat.one_lt_two dim
  subst w
  obtain ⟨a,rfl⟩ := (basis q).surjective i
  obtain ⟨b,rfl⟩ := (basis q).surjective j
  obtain ⟨c,rfl⟩ := (basis s).surjective u
  obtain ⟨z,rfl⟩ := (basis s).surjective v
  change step (stepOf (padLocal s g) inverse) _ _ = if basis s c = basis s z then step (stepOf g inverse) _ _ else 0
  simp only [pairBasis_apply, Equiv.symm_apply_apply]
  cases inverse
  · simpa only [step_forward, (basis s).injective.eq_iff] using local_entry g a b c z
  · simp only [step_inverse, Matrix.conjTranspose_apply, local_entry, (basis s).injective.eq_iff]
    by_cases eq : c = z <;> simp [eq, eq_comm (a := z)]

/-- Tensor the original operator with identity using the addressed suffix order. -/
def extendMatrix {q s : ℕ} (A : Operator (2^q)) : Operator (2^(q+s)) :=
  (A ⊗ₖ (1 : Operator (2^s))).submatrix (pairBasis q s).symm (pairBasis q s).symm

theorem extendMatrix_entry {q s : ℕ} (A : Operator (2^q)) (i j : Fin (2^q)) (u v : Fin (2^s)) :
    extendMatrix A (pairBasis q s (i,u)) (pairBasis q s (j,v)) = if u = v then A i j else 0 := by
  simp only [extendMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change A i j * (1 : Operator (2^s)) u v = _
  simp [Matrix.one_apply, mul_ite]

private theorem extendMatrix_mul {q s : ℕ} (A B : Operator (2^q)) :
    extendMatrix (s := s) (A*B) = extendMatrix A * extendMatrix B := by
  rw [extendMatrix, extendMatrix, extendMatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem extendMatrix_one (q s : ℕ) : extendMatrix (q := q) (s := s) 1 = 1 := by
  rw [extendMatrix, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem step_pad {q : ℕ} (s : ℕ) (g : Step gates (2^q)) : step (padStep s g) = extendMatrix (step g) := by
  ext a b : 1
  obtain ⟨⟨i,u⟩,rfl⟩ := (pairBasis q s).surjective a
  obtain ⟨⟨j,v⟩,rfl⟩ := (pairBasis q s).surjective b
  rw [step_pad_entry, extendMatrix_entry]

theorem run_pad {q : ℕ} (s : ℕ) (l : List (Step gates (2^q))) : run (padWord s l) = extendMatrix (run l) := by
  induction l with
  | nil => exact (extendMatrix_one q s).symm
  | cons g l ih =>
    change run (padWord s l) * step (padStep s g) = extendMatrix (run l * step g)
    rw [ih, step_pad, extendMatrix_mul]

theorem run_pad_entry {q : ℕ} (s : ℕ) (l : List (Step gates (2^q))) (i j : Fin (2^q)) (u v : Fin (2^s)) :
    run (padWord s l) (pairBasis q s (i,u)) (pairBasis q s (j,v)) =
      if u = v then run l i j else 0 := by
  rw [run_pad, extendMatrix_entry]

theorem pairBasis_zero (q s : ℕ) : pairBasis q s (zeroBasis q, zeroBasis s) = zeroBasis (q+s) := by
  rw [pairBasis_apply]
  change basis (q+s) (Fin.append ((basis q).symm (basis q (fun _ => false)))
    ((basis s).symm (basis s (fun _ => false)))) = basis (q+s) (fun _ => false)
  simp only [Equiv.symm_apply_apply]
  apply congrArg (fun x : Bits (q+s) => basis (q+s) x)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

/-- A word starting at physical zero leaves the whole extra suffix at zero. -/
theorem initialized_column {q : ℕ} (s : ℕ) (l : List (Step gates (2^q))) (i : Fin (2^q)) (u : Fin (2^s)) :
    run (padWord s l) (pairBasis q s (i,u)) (zeroBasis (q+s)) =
      if u = zeroBasis s then run l i (zeroBasis q) else 0 := by
  rw [← pairBasis_zero, run_pad_entry]

end
end OwfCommit.CHVStartupWirePadding
