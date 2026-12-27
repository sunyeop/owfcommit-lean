import OwfCommit.Circuits.RowSynthesis.History
import OwfCommit.Circuits.RowSynthesis.Diagonal

/-! Enabling a probe does not require controlling a sender circuit.
The sender's basis change and its adjoint are unconditional. Only
the intervening Boolean reflection sees the enable wires. -/
namespace OwfCommit.RowSynthesisEnabled

open Matrix SimulatorCost VerifierInputWalk RowSynthesisHadamard RowSynthesisHistory
open RowSynthesisPorts RowSynthesisProbe
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
   {p n : ℕ} {u v : Steps p} {E : Matrix (Space p) A ℂ}

def around (u v : Steps p) := u ++ v ++ backward u

theorem controlled_product {U V : Matrix A A ℂ} {x : Bool}
    (a : Moves u E E (choice U x)) (b : Moves v E E (choice V x)) :
    Moves (u++v) E E (choice (V*U) x) := by
  have e : choice (V*U) x = choice V x * choice U x := by cases x <;> simp [choice]
  rw [e]
  exact a.thenDo b

theorem guarded {U D : Matrix A A ℂ} {x : Bool}
    (a : Moves u E E U) (g : U*Uᴴ = 1) (d : Moves v E E (choice D x)) :
    Moves (around u v) E E (choice (Uᴴ * D * U) x) := by
  have q : Uᴴ * U = 1 := mul_eq_one_comm.mp g
  have e : choice (Uᴴ * D * U) x = Uᴴ * (choice D x * U) := by
    cases x <;> simp [choice,q,Matrix.mul_assoc]
  rw [e]
  exact (a.thenDo d).thenDo (a.inverse g)

theorem by_basis {U : Matrix A A ℂ} {K L : Matrix A B ℂ} {x : Bool}
    (a : Moves u E E U) (g : U*Uᴴ = 1) (prepared : U*K = L)
    (d : Moves v E E (choice (reflect K) x)) :
    Moves (around (backward u) v) E E (choice (reflect L) x) := by
  have q : Uᴴ * U = 1 := mul_eq_one_comm.mp g
  have e : reflect L = (Uᴴ)ᴴ * reflect K * Uᴴ := by
    rw [← prepared,reflect,reflect,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,Matrix.sub_mul,Matrix.add_mul,g]
    simp only [Matrix.mul_assoc]
  rw [e]
  apply guarded (a.inverse g) _ d
  rwa [Matrix.conjTranspose_conjTranspose]

def step (h body mix : Steps p) := h ++ (body ++ mix) ++ h

theorem tests {U : Matrix A A ℂ} {K : Matrix A B ℂ}
    {e : Bits n → Matrix (Space p) A ℂ} {h body mix : Fin n → Steps p}
    (H : ∀ i x, Moves (h i) (localize e i x) (localize e i x) (had A))
    (G : ∀ i x, Moves (body i) (e x) (e x) (choice U (x i)))
    (R : ∀ i x, Moves (mix i) (e x) (e x) (choice (reflect K) (x i))) :
    Tests (walk U K) e (fun i => step (h i) (body i) (mix i)) := by
  intro i x
  have e1 : Moves (body i ++ mix i) (localize e i x) (localize e i x)
      (Matrix.blockDiagonal (choice (walk U K))) := by
    apply Moves.group
    intro b
    simpa only [Function.update_self,RowSynthesisProbe.walk] using controlled_product
      (G i (Function.update x i b)) (R i (Function.update x i b))
  rw [query,Matrix.mul_assoc]
  exact ((H i x).thenDo e1).thenDo (H i x)

end
end OwfCommit.RowSynthesisEnabled
