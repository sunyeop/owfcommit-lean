import OwfCommit.Hashing.InteractiveHashing
import Mathlib.Analysis.Real.Sqrt

/-!
# Conditional collision bound for triangular interactive hashing

The receiver's row chooser may adapt to every preceding sender response. For
a fixed receiver, the response word determines the full public view, and
together with the private index it determines the full input label.
-/

namespace OwfCommit.InteractiveHashing

open scoped BigOperators

/-- A fixed receiver's next valid row suffix and its two continuations. -/
def Receiver : ℕ → ℕ → Type
  | 0, _ => Unit
  | m + 1, k => Bits (k + m) × (Bool → Receiver m k)

/-- Run the honest sender against the adaptive row chooser. -/
def execute : {m k : ℕ} → Receiver m k → Bits (k + m) → PublicTranscript m k
  | 0, _, _, _ => ()
  | _ + 1, _, (h, next), y =>
    let c := innerProduct (cons true h) y
    ((h, c), execute (next c) (Fin.tail y))

/-- Reconstruct the receiver's full public view from the sender responses. -/
def follow : {m k : ℕ} → Receiver m k → Bits m → PublicTranscript m k
  | 0, _, _, _ => ()
  | _ + 1, _, (h, next), c => ((h, c 0), follow (next (c 0)) (Fin.tail c))

theorem execute_eq_follow {m k : ℕ} (R : Receiver m k) (y : Bits (k + m)) :
    execute R y = follow R (responses (execute R y)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Bits (k + m) × (Bool → Receiver m k) at R
    obtain ⟨h, next⟩ := R
    let c := innerProduct (cons true h) y
    let t := execute (next c) (Fin.tail y)
    change ((h, c), t) = ((h, c), follow (next c) (Fin.tail (cons c (responses t))))
    rw [Fin.tail_cons]
    exact congrArg (fun u : PublicTranscript m k => ((h, c), u))
      (ih (next c) (Fin.tail y))

theorem honest_on_executed_rows {m k : ℕ} (R : Receiver m k) (y : Bits (k + m)) :
    honestTranscript (challenges (execute R y)) y = execute R y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Bits (k + m) × (Bool → Receiver m k) at R
    obtain ⟨h, next⟩ := R
    let c := innerProduct (cons true h) y
    let t := execute (next c) (Fin.tail y)
    change ((h, c), honestTranscript (challenges t) (Fin.tail y)) = ((h, c), t)
    rw [ih]

/-- The encoded outcome is the public response word and the private index. -/
def outcome {m k : ℕ} (R : Receiver m k) (y : Bits (k + m)) : Bits m × Bits k :=
  (responses (execute R y), privateIndex (m := m) y)

theorem lookup_outcome {m k : ℕ} (R : Receiver m k) (y : Bits (k + m)) :
    lookup (follow R (outcome R y).1) (outcome R y).2 = y := by
  change lookup (follow R (responses (execute R y))) (privateIndex (m := m) y) = y
  rw [← execute_eq_follow]
  exact (honest_on_executed_rows R y) ▸ lookup_honest (challenges (execute R y)) y

theorem outcome_injective {m k : ℕ} (R : Receiver m k) : Function.Injective (outcome R) :=
  (show Function.LeftInverse (fun p : Bits m × Bits k => lookup (follow R p.1) p.2) (outcome R)
    from lookup_outcome R).injective

noncomputable def outcomeEquiv {m k : ℕ} (R : Receiver m k) :
    Bits (k + m) ≃ Bits m × Bits k :=
  Equiv.ofBijective (outcome R) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨outcome_injective R, by simp [Fintype.card_bool, pow_add, mul_comm]⟩)

theorem outcome_lookup {m k : ℕ} (R : Receiver m k) (p : Bits m × Bits k) :
    outcome R (lookup (follow R p.1) p.2) = p := by
  obtain ⟨y, hy⟩ := (outcomeEquiv R).surjective p
  change outcome R y = p at hy
  rw [← hy, lookup_outcome]

/-- The joint weight at the actual outcome, obtained by public lookup. -/
def jointWeight {m k : ℕ} (R : Receiver m k) (p : Bits (k + m) → ℝ)
    (c : Bits m) (d : Bits k) : ℝ :=
  p (lookup (follow R c) d)

theorem jointWeight_outcome {m k : ℕ} (R : Receiver m k) (p : Bits (k + m) → ℝ)
    (y : Bits (k + m)) : jointWeight R p (outcome R y).1 (outcome R y).2 = p y :=
  congrArg p (lookup_outcome R y)

theorem sum_jointWeight_sq {m k : ℕ} (R : Receiver m k) (p : Bits (k + m) → ℝ) :
    (∑ c, ∑ d, jointWeight R p c d ^ 2) = ∑ y, p y ^ 2 := by
  rw [← Fintype.sum_prod_type']
  calc
    (∑ x : Bits m × Bits k, jointWeight R p x.1 x.2 ^ 2) =
      ∑ y : Bits (k + m), jointWeight R p (outcome R y).1 (outcome R y).2 ^ 2 :=
      ((outcomeEquiv R).sum_comp (fun x => jointWeight R p x.1 x.2 ^ 2)).symm
    _ = ∑ y, p y ^ 2 := by simp only [jointWeight_outcome]

/-- For nonnegative joint weights, this is the square root of the collision
probability of the normalized fiber times the probability of the fiber. -/
noncomputable def sqrtCollision {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  Real.sqrt (∑ a, p a ^ 2)

/-- HNORV Lemma 6.9 at one fixed side-information value and receiver tape. -/
theorem sqrtCollision_execute_le {m k : ℕ} (R : Receiver m k) (p : Bits (k + m) → ℝ) :
    (∑ c, sqrtCollision (jointWeight R p c)) ≤ Real.sqrt ((2 : ℝ) ^ m) * sqrtCollision p := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Bits m))
    (fun _ => 1) (fun c => sqrtCollision (jointWeight R p c))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  unfold sqrtCollision at *
  simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), sum_jointWeight_sq] at h
  exact h

/-- Entropy loss under adaptive triangular hashing conditional on any finite
prior side information. The receiver strategy can depend on that information. -/
theorem conditionalSqrtCollision_execute_le {W : Type*} [Fintype W] {m k : ℕ}
    (R : W → Receiver m k) (p : W → Bits (k + m) → ℝ) :
    (∑ w, ∑ c, sqrtCollision (jointWeight (R w) (p w) c)) ≤
      Real.sqrt ((2 : ℝ) ^ m) * ∑ w, sqrtCollision (p w) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => sqrtCollision_execute_le (R w) (p w)

end OwfCommit.InteractiveHashing
