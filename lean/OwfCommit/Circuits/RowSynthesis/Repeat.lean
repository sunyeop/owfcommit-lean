import OwfCommit.Circuits.RowSynthesis.Hadamard

/-! A chronological probe circuit. Step zero touches the head probe
and the shared register. Recursion leaves that probe untouched and acts
on the remaining tail. -/
namespace OwfCommit.RowSynthesisRepeat

open Matrix RowSynthesisBank RowSynthesisProbe RowSynthesisHadamard
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

def liftAt (e : C ≃ A × B) (U : Matrix A A ℂ) :=
  (Matrix.blockDiagonal (fun _ : B => U)).submatrix e e

theorem lift_gram (e : C ≃ A × B) (U : Matrix A A ℂ) (g : Uᴴ * U = 1) :
    (liftAt e U)ᴴ * liftAt e U = 1 := by
  have h := block_gram (fun _ : B => U) (fun _ => g)
  rw [liftAt,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h,Matrix.submatrix_one_equiv]

omit [DecidableEq A] [DecidableEq C] in
theorem lift_act (e : C ≃ A × B) (U : Matrix A A ℂ)
    (M N : Matrix C D ℂ) (f : B → Matrix A D ℂ)
    (input : M.submatrix e.symm id = bank f)
    (output : N.submatrix e.symm id = bank (fun b => U * f b)) :
    liftAt e U * M = N := by
  have h : liftAt e U * M = (Matrix.blockDiagonal (fun _ : B => U) *
      M.submatrix e.symm id).submatrix e id := by
    rw [← Matrix.submatrix_mul_equiv _ _ e e id]
    simp [Matrix.submatrix_submatrix,liftAt]
  rw [h,input,controlled,← output]
  simp [Matrix.submatrix_submatrix]

def first (A : Type) (n : ℕ) : (A × Bits (n+1)) ≃ (A × Bool) × Bits n where
  toFun p := ((p.1,p.2 0),Fin.tail p.2)
  invFun p := (p.1.1, Fin.cons p.1.2 p.2)
  left_inv p := by simp
  right_inv p := by simp

def rest (A : Type) (n : ℕ) : (A × Bits (n+1)) ≃ (A × Bits n) × Bool where
  toFun p := ((p.1,Fin.tail p.2),p.2 0)
  invFun p := (p.1.1,Fin.cons p.2 p.1.2)
  left_inv p := by simp
  right_inv p := by simp

def zero (n : ℕ) : Bits n := fun _ => false

def probes (W : Matrix A A ℂ) : (n : ℕ) → Matrix (A × Bits n) (A × Bits n) ℂ
  | 0 => 1
  | n+1 => liftAt (rest A n) (probes W n) * liftAt (first A n) (query W)

theorem repeat_gram (W : Matrix A A ℂ) (g : Wᴴ * W = 1) (n : ℕ) :
    (probes W n)ᴴ * probes W n = 1 := by
  induction n with
  | zero => simp [probes]
  | succ n ih =>
    rw [probes,Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (liftAt (rest A n) _)ᴴ,lift_gram _ _ ih,
      Matrix.one_mul,lift_gram _ _ (query_gram W g)]

private def started (W : Matrix A A ℂ) (n : ℕ) : Matrix (A × Bits (n+1)) A ℂ :=
  bank fun h => if Fin.tail h = zero n then test W (h 0) else 0

private theorem start (W : Matrix A A ℂ) (n : ℕ) :
    liftAt (first A n) (query W) * blank A (zero (n+1)) = started W n := by
  apply lift_act _ _ _ _ (fun t => if t = zero n then blank A false else 0)
  · ext ⟨⟨i,b⟩,t⟩ j : 1
    have e : (Fin.cons b t : Bits (n+1)) = zero (n+1) ↔ b = false ∧ t = zero n := by
      constructor
      · intro same
        exact ⟨by simpa [zero] using congrFun same 0,by funext i; simpa [zero] using congrFun same i.succ⟩
      · rintro ⟨rfl,rfl⟩
        exact Fin.cons_self_tail (zero (n+1))
    simp only [Matrix.submatrix_apply, first, Equiv.coe_fn_symm_mk, id_eq,blank,bank,e]
    split_ifs <;> simp_all [bank]
  · ext ⟨⟨i,b⟩,t⟩ j : 1
    simp only [Matrix.submatrix_apply,first,Equiv.coe_fn_symm_mk,id_eq,started,bank,
      Fin.tail_cons,Fin.cons_zero]
    by_cases h : t = zero n <;> simp [h,query_blank,bank]

theorem repeat_blank (W : Matrix A A ℂ) (n : ℕ) :
    probes W n * blank A (zero n) = bank (path W n) := by
  induction n with
  | zero =>
    rw [probes,Matrix.one_mul,blank]
    apply congrArg bank
    funext h
    rw [ite_eq_left (Subsingleton.elim _ _),path]
  | succ n ih =>
    rw [probes,Matrix.mul_assoc,start]
    apply lift_act _ _ _ _ (fun b => blank A (zero n) * test W b)
    · ext ⟨⟨i,t⟩,b⟩ j : 1
      simp only [Matrix.submatrix_apply,rest,Equiv.coe_fn_symm_mk,id_eq,started,blank,bank_mul,
        bank,Fin.tail_cons,Fin.cons_zero]
      by_cases h : t = zero n <;> simp [h]
    · simp_rw [← Matrix.mul_assoc, ih, bank_mul]
      ext ⟨⟨i,t⟩,b⟩ j : 1
      simp [rest,path,bank]

end
end OwfCommit.RowSynthesisRepeat
