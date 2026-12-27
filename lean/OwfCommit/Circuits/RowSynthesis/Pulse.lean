import OwfCommit.Circuits.RowSynthesis.Ports
import OwfCommit.Circuits.RowSynthesis.Walsh

/-! Lift a literal sequence of addressed Hadamards to an encoded
register. A field may be any finite label type with a bit equivalence,
including the padded rational coin and the correction grid. -/
namespace OwfCommit.RowSynthesisPulse

open Matrix SimulatorCost VerifierInputWalk FiniteGateSet
open RowSynthesisBank RowSynthesisHadamard RowSynthesisPorts
open RowSynthesisWalsh (Field wires ket walsh)
open scoped Classical Kronecker
noncomputable section
set_option maxHeartbeats 500000

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {q n : ℕ}

def place (e : A → Bits q) : Matrix (Space q) A ℂ := fun i a => ket (e a) i ()

omit [Fintype A] in
theorem place_gram {e : A → Bits q} (h : Function.Injective e) :
    (place e)ᴴ * place e = 1 := by
  ext i j : 1
  simp [place,ket,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,h.eq_iff,eq_comm]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem grouped (e : B → A → Bits q) :
    ports (fun b => place (e b)) = place (fun x => e x.2 x.1) := rfl

def bath (A : Type) [DecidableEq A] (σ : B ≃ Bits n) :=
  (1:Matrix A A ℂ) ⊗ₖ (walsh n).submatrix σ σ

theorem initialized (σ : B ≃ Bits n) {b : B} (h : σ b = fun _ => false) :
    bath A σ * blank A b = RowSynthesisBank.fair A B := by
  rw [bath,blank,mix]
  apply congrArg bank
  funext z
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [ite_eq_left rfl,Matrix.submatrix_apply,h,RowSynthesisWalsh.blank,
      Fintype.card_congr σ]
    ext i j : 1
    simp [Complex.real_smul]
  · intro x _ ne
    simp [ne]

omit [DecidableEq B] in
theorem apply_block (e : B → A → Bits q) (l : Steps q) (T : Matrix B B ℂ)
    (h : ∀ a x, run l * ket (e x a) = ∑ y, T y x • ket (e y a)) :
    Moves l (ports (fun x => place (e x))) (ports (fun x => place (e x)))
      ((1:Matrix A A ℂ) ⊗ₖ T) := by
  unfold Moves
  ext i ⟨a,x⟩ : 1
  change (run l * ket (e x a)) i () = _
  rw [h,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · apply Finset.sum_congr rfl
    intro y _
    simp only [Matrix.kroneckerMap_apply,Matrix.one_apply_eq,one_mul,
      Matrix.smul_apply,smul_eq_mul]
    rw [mul_comm]
    rfl
  · intro b _ ne
    simp [Matrix.one_apply_ne ne]

omit [DecidableEq B] in
theorem move (σ : B ≃ Bits n) (e : B → A → Bits q) (a : Fin n → Fin q)
    (h : ∀ i, Field a (fun x => e (σ.symm x) i)) :
    Moves (wires a) (ports (fun x => place (e x))) (ports (fun x => place (e x))) (bath A σ) := by
  apply apply_block
  intro i x
  have t := RowSynthesisWalsh.transform (h i) (σ x)
  rw [← σ.sum_comp] at t
  simpa only [Equiv.symm_apply_apply,Matrix.submatrix_apply] using t

omit [Fintype A] [DecidableEq A] in
theorem field_entry (e : Bool → A → Bits q) (i : Fin q)
    (h : ∀ a x b, e b a = Function.update (e x a) i b) (a : A) (x : Bool) :
    run [stepOf (.h i)] * ket (e x a) =
      ∑ b, hMatrix b x • ket (e b a) := by
  have eq : e x a i = x := by simpa using congrFun (h a x x) i
  rw [RowSynthesisWalsh.single,eq]
  exact Finset.sum_congr rfl (fun b _ => by rw [← h a x b])

theorem bit_move (e : Bool → A → Bits q) (i : Fin q)
    (h : ∀ a x b, e b a = Function.update (e x a) i b) :
    Moves [stepOf (.h i)] (ports (fun b => place (e b))) (ports (fun b => place (e b))) (had A) :=
  apply_block _ _ _ (field_entry e i h)

end
end OwfCommit.RowSynthesisPulse
