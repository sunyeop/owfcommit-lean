import V19CHVQueryReflection

/-! The canonical query can be run on a common subset of the sender's
basis. The subset needs to contain only the blank and the nonzero Kraus
coordinates of every row. Mixing the query rows and taking adjoints
preserve this restriction throughout the complete oracle word. -/
namespace OwfCommit.V19CHVQuerySupport

open ClassicalInteraction Matrix NativeSenderOpening V19HeavyParentInstrument V19CHVQueryExecution
open scoped Classical Kronecker
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Y Q : Type} [Fintype Y] {d : ℕ} (P : Y → Program (Option (Bool × Q)) d)
  (keep : Sender P → Prop)

abbrev Basis := {s : Sender P // keep s}

def inclusion : Matrix (Sender P) (Basis P keep) ℂ := fun i j => if i = j.val then 1 else 0

theorem isometry : (inclusion P keep)ᴴ * inclusion P keep = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i.val (Finset.mem_univ _)]
  · simp [inclusion,Matrix.one_apply,Subtype.val_inj]
  · intro s _ ne
    simp [inclusion,ne]

def smaller {T : Type} (A : Matrix (Sender P) T ℂ) : Matrix (Basis P keep) T ℂ :=
  A.submatrix Subtype.val id

theorem recover {T : Type} (A : Matrix (Sender P) T ℂ) (zero : ∀ i, ¬keep i → ∀ t, A i t = 0) :
    inclusion P keep * smaller P keep A = A := by
  ext i j : 1
  by_cases hit : keep i
  · let s : Basis P keep := ⟨i,hit⟩
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · simp [s,inclusion,smaller]
    · intro t _ ne
      have h : i ≠ t.val := fun eq => ne (Subtype.ext eq.symm)
      simp [inclusion,h]
  · have h : ∀ t : Basis P keep, i ≠ t.val := fun t eq => hit (eq ▸ t.property)
    simp [Matrix.mul_apply,inclusion,h,zero i hit j]

def gate (y : Y) : Matrix (Basis P keep) (Basis P keep) ℂ :=
  let D := smaller P keep (origin P) - smaller P keep (V19CHVQueryReflection.columns P y)
  1 - D * Dᴴ

def phase (wanted : Y → Bool) : Matrix (Basis P keep × Y) (Basis P keep × Y) ℂ :=
  Matrix.diagonal fun z => if replyBit P z.1.val = wanted z.2 then 1 else -1

def eval : Query Y → Matrix (Basis P keep × Y) (Basis P keep × Y) ℂ
  | .forward => blockDiagonal (gate P keep)
  | .reverse => (blockDiagonal (gate P keep))ᴴ
  | .rows U => (1 : Matrix (Basis P keep) (Basis P keep) ℂ) ⊗ₖ U
  | .sign w => phase P keep w

def word : List (Query Y) → Matrix (Basis P keep × Y) (Basis P keep × Y) ℂ
  | [] => 1
  | g::tail => word tail * eval P keep g

def rows := (inclusion P keep) ⊗ₖ (1 : Matrix Y Y ℂ)

omit [Fintype Y] in
private theorem rows_block : rows P keep = blockDiagonal (fun _ : Y => inclusion P keep) := by
  ext ⟨i,y⟩ ⟨j,z⟩ : 1
  by_cases h : y = z
  · subst z
    simp [rows,Matrix.blockDiagonal]
  · simp [rows,Matrix.blockDiagonal,h]

/-- The smallest common coordinate subset picked by the initialized columns. -/
def support (i : Sender P) : Prop :=
  (∃ j, origin P i j ≠ 0) ∨ ∃ y j, V19CHVQueryReflection.columns P y i j ≠ 0

variable (covers : ∀ i, support P i → keep i)
include covers

theorem gate_restrict (y : Y) : V19CHVQueryExecution.gate P y * inclusion P keep =
    inclusion P keep * gate P keep y := by
  have start := recover P keep (origin P) (fun i no j => by
    by_contra h; exact no (covers i (Or.inl ⟨j,h⟩)))
  have prepared := recover P keep (V19CHVQueryReflection.columns P y) (fun i no j => by
    by_contra h; exact no (covers i (Or.inr ⟨y,j,h⟩)))
  rw [V19CHVQueryReflection.gate_eq,← start,← prepared,← Matrix.mul_sub,Matrix.conjTranspose_mul,
    gate, Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub (inclusion P keep) 1,Matrix.mul_one]
  simp only [Matrix.mul_assoc,isometry,Matrix.mul_one]

theorem query_restrict (g : Query Y) : evalQuery P g * rows P keep = rows P keep * eval P keep g := by
  cases g with
  | forward =>
    rw [evalQuery,controlledGate,eval,rows_block,← blockDiagonal_mul,← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext (gate_restrict P keep covers))
  | reverse =>
    rw [evalQuery,V19CHVQueryReflection.controlled_hermitian,controlledGate,eval,
      blockDiagonal_conjTranspose,rows_block,← blockDiagonal_mul,← blockDiagonal_mul]
    apply congrArg blockDiagonal
    funext y
    simpa only [Function.comp_apply,gate,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using gate_restrict P keep covers y
  | rows U =>
    simp only [evalQuery,rows,eval,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  | sign w =>
    ext ⟨i,y⟩ ⟨j,z⟩ : 1
    simp only [evalQuery,V19CHVQueryExecution.phase,rows,eval,phase,Matrix.diagonal_mul,
      Matrix.mul_diagonal,Matrix.kronecker_apply,Matrix.one_apply,inclusion]
    by_cases h : i = j.val <;> by_cases e : y = z <;> simp [h,e]

theorem word_restrict (code : List (Query Y)) : evalWord P code * rows P keep =
    rows P keep * word P keep code := by
  induction code with
  | nil => simp [evalWord,word]
  | cons g tail ih =>
    rw [evalWord,word,Matrix.mul_assoc,query_restrict P keep covers,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

omit covers in
theorem support_suffices (code : List (Query Y)) : evalWord P code * rows P (support P) =
    rows P (support P) * word P (support P) code := word_restrict P _ (fun _ h => h) code

end
end OwfCommit.V19CHVQuerySupport
