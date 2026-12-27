import OwfCommit.Circuits.RowSynthesis.Block
import OwfCommit.Simulation.VerifierInput.Walk

/-! Coherent movement through a physical gate list. Grouped columns
allow untouched registers to remain entangled with the active data. -/
namespace OwfCommit.RowSynthesisPorts

open Matrix SimulatorCost VerifierInputWalk RowSynthesisBank RowSynthesisHadamard
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

variable {A B C D H : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype H]

def ports (e : B → Matrix H A ℂ) : Matrix H (A × B) ℂ := fun i j => e j.2 i j.1

omit [Fintype A] [Fintype B] [Fintype H] in
theorem unpack (E : Matrix H (A × B) ℂ) :
    ports (fun b => E.submatrix id (fun a => (a,b))) = E := rfl

omit [Fintype A] [Fintype B] [Fintype C] in
theorem port_mul (L : Matrix C H ℂ) (e : B → Matrix H A ℂ) :
    L * ports e = ports (fun b => L * e b) := rfl

omit [Fintype C] [Fintype H] in
theorem concatenate (e : B → Matrix H A ℂ) (f : B → Matrix A C ℂ) :
    ports e * bank f = ∑ b, e b * f b := by
  ext i j : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm,Matrix.sum_apply]
  rfl

omit [Fintype H] in
theorem extract [DecidableEq B] [DecidableEq A] (e : B → Matrix H A ℂ) (b : B) :
    ports e * blank A b = e b := by
  rw [blank,concatenate,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp
  · intro a _ ne
    simp [ne]

omit [Fintype H] in
theorem fair [DecidableEq A] (e : B → Matrix H A ℂ) :
    ports e * RowSynthesisBank.fair A B = (Real.sqrt (Fintype.card B))⁻¹ • ∑ b, e b := by
  rw [RowSynthesisBank.fair,concatenate]
  simp only [Matrix.mul_smul,Matrix.mul_one,Finset.smul_sum]

omit [Fintype H] [Fintype C] in
theorem branching [DecidableEq B] (e : B → Matrix H A ℂ) (L : B → Matrix A C ℂ) :
    ports e * Matrix.blockDiagonal L = ports (fun b => e b * L b) := by
  ext i ⟨j,b⟩ : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp [ports]
  · intro a _ ne
    simp [Matrix.blockDiagonal_apply,ne]

omit [Fintype A] [Fintype B] in
theorem left_orthogonal [DecidableEq A] [DecidableEq B]
    (e : B → Matrix H A ℂ) (disjoint : ∀ b c, (e b)ᴴ * e c = if b = c then 1 else 0) :
    (ports e)ᴴ * ports e = 1 := by
  ext ⟨i,b⟩ ⟨j,c⟩ : 1
  change ((e b)ᴴ * e c) i j = _
  rw [disjoint]
  by_cases h : b = c <;> simp [h,Matrix.one_apply]

variable {p : ℕ}
abbrev Space (p : ℕ) := Fin (2^p)

def Moves (u : Steps p) (E : Matrix (Space p) A ℂ) (F : Matrix (Space p) B ℂ)
    (M : Matrix B A ℂ) := run u * E = F * M

variable {u v : Steps p} {E : Matrix (Space p) A ℂ} {F : Matrix (Space p) B ℂ}
    {G : Matrix (Space p) C ℂ} {M : Matrix B A ℂ} {N : Matrix C B ℂ}

omit [Fintype A] in
theorem Moves.thenDo (h : Moves u E F M) (k : Moves v F G N) : Moves (u++v) E G (N*M) := by
  unfold Moves at *
  rw [run_append,Matrix.mul_assoc,h,← Matrix.mul_assoc,k,Matrix.mul_assoc]

theorem Moves.inverse [DecidableEq B] (h : Moves u E F M) (onto : M*Mᴴ = 1) :
    Moves (backward u) F E Mᴴ := by
  have g := run_unitary u
  have a : (run u)ᴴ * run u = 1 := Unitary.coe_star_mul_self
    (⟨run u, Matrix.mem_unitaryGroup_iff.mpr g⟩ : Matrix.unitaryGroup (Space p) ℂ)
  unfold Moves at *
  rw [run_backward]
  calc
    _ = (run u)ᴴ * (F * M * Mᴴ) := by rw [Matrix.mul_assoc F,onto,Matrix.mul_one]
    _ = _ := by rw [← h,← Matrix.mul_assoc,← Matrix.mul_assoc,a,Matrix.one_mul]

omit [Fintype A] in
theorem Moves.group [DecidableEq C] {e : C → Matrix (Space p) A ℂ}
    {f : C → Matrix (Space p) B ℂ} {T : C → Matrix B A ℂ}
    (h : ∀ c, Moves u (e c) (f c) (T c)) :
    Moves u (ports e) (ports f) (Matrix.blockDiagonal T) := by
  unfold Moves
  rw [port_mul,branching]
  exact congrArg ports (funext h)

omit [Fintype C] in
theorem Moves.act (h : Moves u E F M) (V : Matrix A C ℂ) :
    run u * (E*V) = F * (M*V) := by
  unfold Moves at h
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc]

end
end OwfCommit.RowSynthesisPorts
