import OwfCommit.Circuits.Gates.FiniteGateSet
import OwfCommit.Hashing.InteractiveHashing

/-! Addressed Hadamards on an arbitrary field, with every other bit
unchanged. The field order follows the same Walsh convention as the
native Fourier query. -/
namespace OwfCommit.RowSynthesisWalsh

open Matrix SimulatorCost FiniteGateSet InteractiveHashing
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

variable {q n : ℕ}

abbrev Steps (q : ℕ) := List (Step gates (2^q))

def walsh (n : ℕ) : Matrix (Bits n) (Bits n) ℂ := fun x y =>
  (Real.sqrt (Fintype.card (Bits n)) : ℂ)⁻¹ * if innerProduct x y then -1 else 1

def ket (x : Bits q) : Matrix (Fin (2^q)) Unit ℂ := fun i _ => if i = basis q x then 1 else 0

def wires (a : Fin n → Fin q) : Steps q :=
  List.ofFn (fun i => stepOf (.h (a i)))

def Field (a : Fin n → Fin q) (e : Bits n → Bits q) :=
  ∀ x i b, e (Function.update x i b) = Function.update (e x) (a i) b

theorem Field.read {a : Fin n → Fin q} {e : Bits n → Bits q}
    (h : Field a e) (x : Bits n) (i : Fin n) : e x (a i) = x i := by
  simpa only [Function.update_eq_self,Function.update_self] using congrFun (h x i (x i)) (a i)

theorem single (x : Bits q) (i : Fin q) :
    run [stepOf (.h i)] * ket x =
      ∑ b, hMatrix b (x i) • ket (Function.update x i b) := by
  ext j _ : 1
  obtain ⟨y,rfl⟩ := (basis q).surjective j
  have eq (b : Bool) : y = Function.update x i b ↔
      (∀ k : {z : Fin q // z ≠ i}, y k.val = x k.val) ∧ y i = b := by
    constructor
    · rintro rfl
      exact ⟨fun k => Function.update_of_ne k.property _ _,Function.update_self ..⟩
    · rintro ⟨rest,here⟩
      funext z
      by_cases h : z = i
      · simp [h,here]
      · rw [rest ⟨z,h⟩,Function.update_of_ne h]
  simp only [run,Matrix.one_mul,step_forward,Local.denote, Matrix.mul_apply,ket,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq', Finset.mem_univ,ite_true, h_entry,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,(basis q).injective.eq_iff,eq]
  by_cases h : ∀ k : {z : Fin q // z ≠ i}, y k.val = x k.val
  · simp [h]
  · simp only [h,false_and,ite_false,Finset.sum_const_zero]

theorem cons_entry (b : Bool) (z : Bits n) (x : Bits (n+1)) :
    walsh (n+1) (cons b z) x = hMatrix b (x 0) * walsh n z (Fin.tail x) := by
  have card : Fintype.card (Bits (n+1)) = 2 * Fintype.card (Bits n) := by
    rw [← Fintype.card_congr (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),Fintype.card_prod,Fintype.card_bool]
  simp only [walsh,card, Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Complex.ofReal_mul,mul_inv,innerProduct,cons,Fin.cons_zero,Fin.tail_cons,hMatrix,
    invSqrtTwo,Complex.ofReal_inv]
  cases b <;> cases x 0 <;> cases innerProduct z (Fin.tail x) <;> simp

theorem Field.tail {a : Fin (n+1) → Fin q} {e : Bits (n+1) → Bits q}
    (h : Field a e) (b : Bool) :
    Field (Fin.tail a) (fun x => e (cons b x)) := by
  intro x i z
  have eq : cons b (Function.update x i z) = Function.update (cons b x) i.succ z := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [cons,Function.update_of_ne (Ne.symm i.succ_ne_zero)]
    · by_cases a : k = i <;> simp [a,cons]
  dsimp only
  rw [eq,h (cons b x) i.succ z]
  rfl

theorem transform {a : Fin n → Fin q} {e : Bits n → Bits q}
    (h : Field a e) (x : Bits n) :
    run (wires a) * ket (e x) = ∑ y, walsh n y x • ket (e y) := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · simp [wires,run,walsh,innerProduct]
    · intro y _ ne
      exact (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    have split : wires a = [stepOf (.h (a 0))] ++ wires (Fin.tail a) := by
      rw [wires,List.ofFn_succ]
      rfl
    have e0 (b : Bool) : Function.update (e x) (a 0) b = e (cons b (Fin.tail x)) := by
      rw [← h]
      apply congrArg e
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [cons]
      · simp [cons, Fin.tail]
    rw [split,run_append,Matrix.mul_assoc,single,h.read,Matrix.mul_sum,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [e0,Matrix.mul_smul,ih (h.tail b), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    change _ = walsh (n+1) (cons b z) x • ket (e (cons b z))
    rw [cons_entry,smul_smul]

theorem blank (x : Bits n) :
    walsh n x (fun _ => false) = ((Real.sqrt (Fintype.card (Bits n)))⁻¹ : ℝ) := by
  have empty : innerProduct x (fun _ => false) = false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [innerProduct,Bool.and_false,Bool.false_xor]
      exact ih (Fin.tail x)
  simp [walsh,empty]

end
end OwfCommit.RowSynthesisWalsh
