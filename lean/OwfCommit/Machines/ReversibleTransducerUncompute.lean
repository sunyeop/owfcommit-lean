import OwfCommit.Circuits.Gates.FiniteGateSet

/-! Exact compute, copy, and uncompute on physical basis columns. -/
namespace OwfCommit.ReversibleTransducerUncompute

open Matrix SimulatorCost FiniteGateSet
open scoped Classical

abbrev Word (q : ℕ) := List (Step gates (2^q))

noncomputable section

/-- A physical word applies the indicated Boolean map on every basis column. -/
def Realizes {q : ℕ} (word : Word q) (f : Bits q → Bits q) : Prop :=
  ∀ a b, run word (basis q a) (basis q b) = if a = f b then 1 else 0

private theorem mul_column {q : ℕ} {word : Word q} {f : Bits q → Bits q}
    (realizes : Realizes word f) (A : Matrix (Fin (2^q)) (Fin (2^q)) ℂ)
    (i : Fin (2^q)) (b : Bits q) :
    (A * run word) i (basis q b) = A i (basis q (f b)) := by
  rw [Matrix.mul_apply, ← (basis q).sum_comp, Finset.sum_eq_single (f b)]
  · rw [realizes (f b) b, ite_eq_left rfl, mul_one]
  · intro a _ different
    rw [realizes a b, ite_eq_right different, mul_zero]
  · simp

theorem realizes_nil (q : ℕ) : Realizes ([] : Word q) id := by
  intro a b
  simp [run, Matrix.one_apply, (basis q).injective.eq_iff]

/-- Chronological word concatenation composes the corresponding maps. -/
theorem realizes_append {q : ℕ} {body copy : Word q} {f g : Bits q → Bits q}
    (bodyRealizes : Realizes body f) (copyRealizes : Realizes copy g) :
    Realizes (body ++ copy) (g ∘ f) := by
  intro a b
  rw [run_append, mul_column bodyRealizes]
  exact copyRealizes a (f b)

/-- If the copy maps the computed input to the computed target, reversing
the body restores exactly the target basis state. -/
theorem uncompute_entry {q : ℕ} {body copy : Word q} {f g : Bits q → Bits q}
    (bodyRealizes : Realizes body f) (copyRealizes : Realizes copy g)
    (x y : Bits q) (copyAt : g (f x) = f y) :
    ∀ a, run (body ++ copy ++ backward body) (basis q a) (basis q x) = if a = y then 1 else 0 := by
  intro a
  have gram : (run body)ᴴ * run body = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (run_unitary body))
  calc
    run (body ++ copy ++ backward body) (basis q a) (basis q x) =
        ((run body)ᴴ * run copy * run body) (basis q a) (basis q x) := by
      simp only [run_append, run_backward, Matrix.mul_assoc]
    _ = (run body)ᴴ (basis q a) (basis q (g (f x))) := by
      rw [mul_column bodyRealizes, mul_column copyRealizes]
    _ = ((run body)ᴴ * run body) (basis q a) (basis q y) := by
      rw [copyAt, mul_column bodyRealizes]
    _ = if a = y then 1 else 0 := by
      rw [gram]
      simp [Matrix.one_apply, (basis q).injective.eq_iff]

theorem uncompute_length {q : ℕ} (body copy : Word q) :
    (body ++ copy ++ backward body).length = 2*body.length+copy.length := by
  simp only [List.length_append, backward, List.length_reverse, List.length_map]
  omega

end
end OwfCommit.ReversibleTransducerUncompute
