import OwfCommit.Circuits.RowSynthesis.Read
import OwfCommit.Extraction.PivotCircuit.Code

/-! Finite filters commute with adjoining an idle register. The row and
column equivalences can be different, so the statement applies also to
rectangular preparation, postselection and readout matrices. -/
namespace OwfCommit.PivotCircuitBanksMatrix

open Matrix ClassicalInteraction RowSynthesisProbe RowSynthesisBank
open RowSynthesisSlice (slice)
open HeavyWorkspaceSender (Layout)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 700000

variable {s : ℕ} {I J K I' J' K' L : Type}
  {e : I × Fin s ≃ I'} {f : J × Fin s ≃ J'} {g : K × Fin s ≃ K'}

def Copies (e : I × Fin s ≃ I') (f : J × Fin s ≃ J')
    (A : Matrix I J ℂ) (A' : Matrix I' J' ℂ) : Prop :=
  ∀ i j a b, A' (e (i,a)) (f (j,b)) = if a = b then A i j else 0

def extra (e : I × Fin s ≃ I') (L : Type) : (I × L) × Fin s ≃ (I' × L) where
  toFun x := (e (x.1.1,x.2),x.1.2)
  invFun x := (((e.symm x.1).1,x.2),(e.symm x.1).2)
  left_inv x := by simp
  right_inv x := by simp

namespace Copies

variable {A B : Matrix I J ℂ} {A' B' : Matrix I' J' ℂ}

theorem zero : Copies e f 0 0 := by intro i j a b; simp

theorem one [DecidableEq I] [DecidableEq I'] : Copies e e 1 1 := by
  intro i j a b
  by_cases eq : a = b <;> simp [Matrix.one_apply,eq]

theorem neg (h : Copies e f A A') : Copies e f (-A) (-A') := by
  intro i j a b
  simp only [Matrix.neg_apply,h i j a b]
  split <;> simp

theorem add (h : Copies e f A A') (k : Copies e f B B') :
    Copies e f (A+B) (A'+B') := by
  intro i j a b
  simp only [Matrix.add_apply,h i j a b,k i j a b]
  split <;> simp

theorem sub (h : Copies e f A A') (k : Copies e f B B') :
    Copies e f (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem scale (h : Copies e f A A') (x : ℝ) : Copies e f (x • A) (x • A') := by
  intro i j a b
  simp only [Matrix.smul_apply,h i j a b]
  split <;> simp

theorem adj (h : Copies e f A A') : Copies f e Aᴴ A'ᴴ := by
  intro i j a b
  rw [Matrix.conjTranspose_apply,h j i b a,Matrix.conjTranspose_apply]
  by_cases eq : a = b <;> simp [eq,eq_comm]

theorem mul [Fintype J] [Fintype J'] {C : Matrix J K ℂ} {C' : Matrix J' K' ℂ}
    (h : Copies e f A A') (k : Copies f g C C') : Copies e g (A*C) (A'*C') := by
  intro i j a b
  rw [Matrix.mul_apply,← f.sum_comp,Fintype.sum_prod_type,Matrix.mul_apply]
  unfold Copies at h k
  simp only [h,k,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  split <;> simp

theorem sum [Fintype L] {U : L → Matrix I J ℂ} {V : L → Matrix I' J' ℂ}
    (h : ∀ i, Copies e f (U i) (V i)) : Copies e f (∑ i, U i) (∑ i, V i) := by
  intro i j a b
  simp only [Matrix.sum_apply]
  apply Eq.trans (Finset.sum_congr rfl fun l _ => h l i j a b)
  by_cases q : a = b <;> simp [q]

theorem diag [DecidableEq L] {U : L → Matrix I J ℂ} {V : L → Matrix I' J' ℂ}
    (h : ∀ i, Copies e f (U i) (V i)) :
    Copies (extra e L) (extra f L) (Matrix.blockDiagonal U) (Matrix.blockDiagonal V) := by
  rintro ⟨i,l⟩ ⟨j,k⟩ a b
  by_cases eq : l = k
  · subst k
    simpa [Matrix.blockDiagonal_apply,extra] using h l i j a b
  · simp [Matrix.blockDiagonal_apply,extra,eq]

theorem fair [DecidableEq I] [DecidableEq I'] [Fintype L] :
    Copies (extra e L) e (RowSynthesisBank.fair I L) (RowSynthesisBank.fair I' L) := by
  rintro ⟨i,l⟩ j a b
  exact (one (e := e)).scale _ i j a b

theorem part {U : Matrix (I × L) J ℂ} {V : Matrix (I' × L) J' ℂ}
    (h : Copies (extra e L) f U V) (l : L) :
    Copies e f (slice U l) (slice V l) :=
  fun i j a b => h (i,l) j a b

section Probe

variable [DecidableEq I] [DecidableEq I'] [Fintype I] [Fintype I']
  [Fintype J] [Fintype J'] {U : Matrix I I ℂ} {V : Matrix I' I' ℂ}

theorem probes (h : Copies e e U V) (n : ℕ) (x : Bits n) :
    Copies e e (path U n x) (path V n x) := by
  induction n with
  | zero => exact one
  | succ n ih => exact (ih (Fin.tail x)).mul ((one.add (h.scale _)).scale _)

omit [Fintype I] [Fintype I'] in
theorem mirror (h : Copies e f A A') : Copies e e (reflect A) (reflect A') :=
  ((h.mul h.adj).add (h.mul h.adj)).sub one

theorem filter (h : Copies e e U V) (k : Copies e f A A') {n : ℕ} (m : Bits n → ℝ) :
    Copies f f (transform U A m) (transform V A' m) := by
  have w := k.mirror.mul h
  apply mul _ k
  apply mul k.adj
  exact sum fun x => (((w.probes n x).adj).mul (w.probes n x)).scale (m x)

end Probe
end Copies

variable {p q : ℕ} (D : Layout p s) (E : Layout q s)

theorem extend (A : Matrix (Fin q) (Fin p) ℂ) :
    Copies E.coordinates.symm D.coordinates.symm A (D.extend E A) :=
  D.extend_entry E A

theorem eq_extend {A : Matrix (Fin q) (Fin p) ℂ} {B : Matrix (Fin E.dim) (Fin D.dim) ℂ}
    (h : Copies E.coordinates.symm D.coordinates.symm A B) :
    B = D.extend E A := by
  ext i j : 1
  obtain ⟨⟨i,a⟩,rfl⟩ := E.coordinates.symm.surjective i
  obtain ⟨⟨j,b⟩,rfl⟩ := D.coordinates.symm.surjective j
  exact (h i j a b).trans (D.extend_entry E A i j a b).symm

end
end OwfCommit.PivotCircuitBanksMatrix
