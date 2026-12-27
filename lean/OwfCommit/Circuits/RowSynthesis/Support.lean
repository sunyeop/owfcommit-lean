import OwfCommit.Circuits.RowSynthesis.Pulse

/-! Unused fields of a physical word. A one-sided invariant subspace
of a finite unitary is reducing, hence its projector commutes with the
actual gate list and with its reversal. -/
namespace OwfCommit.RowSynthesisSupport

open Matrix SimulatorCost VerifierInputWalk FiniteGateSet
open RowSynthesisPorts RowSynthesisPulse
open RowSynthesisWalsh (ket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000

variable {A B : Type} [Fintype A] [Fintype B] {p : ℕ} {u v : Steps p}

def check (S : Set (Bits p)) : Matrix (Space p) (Space p) ℂ :=
  diagonal fun i => if (basis p).symm i ∈ S then 1 else 0

def Keeps (S : Set (Bits p)) (u : Steps p) : Prop := check S * run u = run u * check S

theorem check_adjoint (S : Set (Bits p)) : (check S)ᴴ = check S := by
  rw [check,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  split <;> simp_all

theorem intersection (S T : Set (Bits p)) : check S * check T = check (S ∩ T) := by
  rw [check,check,check, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [Set.mem_inter_iff]
  split_ifs <;> simp_all

theorem Keeps.append {S : Set (Bits p)} (h : Keeps S u) (k : Keeps S v) : Keeps S (u++v) := by
  unfold Keeps at *
  rw [run_append,← Matrix.mul_assoc,k,Matrix.mul_assoc,h,Matrix.mul_assoc]

theorem Keeps.reverse {S : Set (Bits p)} (h : Keeps S u) : Keeps S (backward u) := by
  unfold Keeps at *
  rw [run_backward]
  simpa only [Matrix.conjTranspose_mul,check_adjoint] using congrArg Matrix.conjTranspose h.symm

omit [Fintype A] in
theorem check_columns (S : Set (Bits p)) (e : A → Bits p) (ok : ∀ a, e a ∈ S) :
    check S * place e = place e := by
  ext i j : 1
  rw [check,Matrix.diagonal_mul]
  by_cases h : i = basis p (e j)
  · rw [h,Equiv.symm_apply_apply,ite_eq_left (ok j),one_mul]
  · simp [place,ket,h]

theorem check_range {e : A → Bits p} (inj : Function.Injective e) :
    check (Set.range e) = place e * (place e)ᴴ := by
  ext i j : 1
  obtain ⟨x,rfl⟩ := (basis p).surjective i
  rw [check, Matrix.diagonal_apply,Equiv.symm_apply_apply,Matrix.mul_apply]
  by_cases h : x ∈ Set.range e
  · obtain ⟨a,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp [place,ket,Matrix.conjTranspose_apply,eq_comm]
    · intro b _ ne
      simp [place,ket,inj.eq_iff, Ne.symm ne]
  · rw [ite_eq_right h]
    simp only [ite_self]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have bad : x ≠ e a := fun eq => h ⟨a,eq.symm⟩
    simp [place,ket,bad]

theorem of_moves [DecidableEq A] {e : A → Bits p} {T : Matrix A A ℂ}
    (inj : Function.Injective e) (h : Moves u (place e) (place e) T) :
    Keeps (Set.range e) u := by
  have g : (run u)ᴴ * run u = 1 := Unitary.coe_star_mul_self
    (⟨run u,Matrix.mem_unitaryGroup_iff.mpr (run_unitary u)⟩ : Matrix.unitaryGroup (Space p) ℂ)
  have iso := place_gram inj
  unfold Moves at h
  have gram : Tᴴ * T = 1 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (place e)ᴴ (place e),
      ← Matrix.mul_assoc (run u)ᴴ (run u),iso,g,Matrix.one_mul] using congrArg (fun M => Mᴴ * M) h.symm
  have onto : T*Tᴴ = 1 := mul_eq_one_comm.mp gram
  unfold Keeps
  rw [check_range inj]
  calc
    _ = run u * (place e * (place e)ᴴ) * (run u)ᴴ * run u := by
      rw [← Matrix.mul_assoc (run u),h]
      have k := congrArg Matrix.conjTranspose h
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at k
      rw [Matrix.mul_assoc _ (place e)ᴴ (run u)ᴴ,k]
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc T Tᴴ,onto,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc _ (run u)ᴴ,g,Matrix.mul_one]

omit [Fintype A] in
theorem Keeps.left {S : Set (Bits p)} (h : Keeps S u)
    {e : A → Bits p} (hs : ∀ a, e a ∈ S) :
    check S * (run u * place e) = run u * place e := by
  unfold Keeps at h
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,check_columns S e hs]

omit [Fintype A] [Fintype B] in
theorem disjoint {S : Set (Bits p)} (h : Keeps S u)
    {e : A → Bits p} {f : B → Bits p} (he : ∀ a, e a ∈ S) (hf : ∀ b, f b ∉ S) :
    (place e)ᴴ * run u * place f = 0 := by
  have out : check S * place f = 0 := by
    ext i b : 1
    rw [check,Matrix.diagonal_mul]
    by_cases eq : i = basis p (f b)
    · simp [eq,hf]
    · simp [place,ket,eq]
  have left : (place e)ᴴ * check S = (place e)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,check_adjoint] using
      congrArg Matrix.conjTranspose (check_columns S e he)
  unfold Keeps at h
  rw [← left,Matrix.mul_assoc _ (check S) (run u),h,Matrix.mul_assoc,Matrix.mul_assoc,out,
    Matrix.mul_zero,Matrix.mul_zero]

end
end OwfCommit.RowSynthesisSupport
