import OwfCommit.Circuits.Interactions.ExchangeAction

/-!
# Register exchange with a spectator reference

The same word undoes the exchange. It permutes both indices of an
arbitrary joint operator, including off-diagonal entries of entangled
inputs. The proof assumes neither normalization nor fresh work bits.
-/
namespace OwfCommit.CircuitExchange

open FiniteGateSet (basis)
open SimulatorCost (run)
open ClassicalInteraction (JointOperator extendReference)
open Matrix
open scoped Kronecker

variable (p a b l : ℕ) (left : a+l ≤ b) (right : b+l ≤ p)

theorem row (x : Bits p) (i : Fin (2^p)) :
    run (word p a b l left right) (basis p (act p a b l left right x)) i =
      if i = basis p x then 1 else 0 := by
  obtain ⟨y,rfl⟩ := (basis p).surjective i
  rw [action]
  simp only [(basis p).injective.eq_iff,(involutive p a b l left right).injective.eq_iff,
    eq_comm (a := x) (b := y)]

theorem self_adjoint : (run (word p a b l left right))ᴴ = run (word p a b l left right) := by
  ext i j : 1
  obtain ⟨x,rfl⟩ := (basis p).surjective i
  have h := row p a b l left right (act p a b l left right x) j
  rw [involutive p a b l left right x] at h
  rw [Matrix.conjTranspose_apply,action,h]
  split <;> simp

theorem twice :
    run (word p a b l left right ++ word p a b l left right) = 1 := by
  have h := SimulatorCost.run_unitary (word p a b l left right)
  rw [self_adjoint] at h
  rw [SimulatorCost.run_append,h]

theorem joint_row (r : ℕ) (x : Bits p) (u : Fin r) (j : Fin (2^p) × Fin r) :
    extendReference (2^p) r (run (word p a b l left right))
      (basis p (act p a b l left right x),u) j =
      if j = (basis p x,u) then 1 else 0 := by
  change (run (word p a b l left right) ⊗ₖ (1 : Operator r)) _ j = _
  rcases j with ⟨i,v⟩
  rw [Matrix.kroneckerMap_apply]
  change run (word p a b l left right) (basis p (act p a b l left right x)) i *
    (1 : Operator r) u v = _
  rw [row,Matrix.one_apply]
  by_cases first : i = basis p x <;> by_cases last : v = u <;> simp [first,last,Ne.symm]

theorem joint (r : ℕ) (ρ : JointOperator (2^p) r) (x y : Bits p) (u v : Fin r) :
    let U := extendReference (2^p) r (run (word p a b l left right))
    (U * ρ * Uᴴ) (basis p (act p a b l left right x),u) (basis p (act p a b l left right y),v) =
      ρ (basis p x,u) (basis p y,v) := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,joint_row,ite_mul,mul_ite,apply_ite star]

end OwfCommit.CircuitExchange
