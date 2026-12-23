import NativeResponseSectors

/-! Reflection identities for a common coordinate embedding, including
physical copies supported outside the embedded semantic workspace. -/
namespace OwfCommit.V19OpeningCommonLayoutAlgebra

open Matrix
open scoped Classical

open private OwfCommit.NativeResponseSectors.insert_gram from NativeResponseSectors

noncomputable section

local notation "E[" e "]" => ProverResponseLaw.insert e

@[simp] theorem insert_right_apply {d q s : ℕ} (e : Fin d ↪ Fin q)
    (M : Matrix (Fin s) (Fin q) ℂ) (i : Fin s) (j : Fin d) : (M * E[e]) i j = M i (e j) := by
  simp [Matrix.mul_apply, ProverResponseLaw.insert, mul_ite]

/-- A rectangular operator is determined by its restrictions to two
coordinate sets that cover all of its input columns. -/
theorem two_range_ext {d q s : ℕ} (i0 i1 : Fin d ↪ Fin q)
    (cover : ∀ j, j ∈ Set.range i0 ∨ j ∈ Set.range i1)
    (L M : Matrix (Fin s) (Fin q) ℂ)
    (h0 : L * E[i0] = M * E[i0]) (h1 : L * E[i1] = M * E[i1]) : L = M := by
  ext i j : 1
  rcases cover j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simpa only [insert_right_apply] using congrArg (fun H : Matrix (Fin s) (Fin d) ℂ => H i k) h0
  · simpa only [insert_right_apply] using congrArg (fun H : Matrix (Fin s) (Fin d) ℂ => H i k) h1

/-- Restriction to a disjoint range annihilates an operator supported
on the first coordinate set. -/
theorem insert_right_adjoint {d e q s : ℕ} (i0 : Fin d ↪ Fin q) (i1 : Fin e ↪ Fin q)
    (distinct : ∀ i j, i0 i ≠ i1 j) (M : Matrix (Fin s) (Fin d) ℂ) :
    M * (E[i0])ᴴ * E[i1] = 0 := by
  rw [Matrix.mul_assoc, V19ResponseReflection.disjoint i0 i1 distinct, Matrix.mul_zero]

/-- The adjoint intertwines into the active private columns if the
remaining physical private columns are orthogonal to the common layout. -/
theorem adjoint_via_two_ranges {d w s q : ℕ} (i0 i1 : Fin s ↪ Fin q)
    (cover : ∀ j, j ∈ Set.range i0 ∨ j ∈ Set.range i1)
    (distinct : ∀ i j, i0 i ≠ i1 j) (T : Matrix (Fin w) (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin s) ℂ) (Xp : Matrix (Fin w) (Fin q) ℂ)
    (hT : Tᴴ * T = 1) (active : Xp * E[i0] = T * X)
    (off : (Xp * E[i1])ᴴ * T = 0) : Xpᴴ * T = E[i0] * Xᴴ := by
  have adjoint : Tᴴ * Xp = X * (E[i0])ᴴ := by
    apply two_range_ext i0 i1 cover
    · rw [Matrix.mul_assoc Tᴴ, active, ← Matrix.mul_assoc Tᴴ, hT, Matrix.one_mul,
        Matrix.mul_assoc X, OwfCommit.NativeResponseSectors.insert_gram, Matrix.mul_one]
    · rw [Matrix.mul_assoc Tᴴ, insert_right_adjoint i0 i1 distinct]
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose off
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose adjoint

/-- A physical reflection can carry additional columns, provided that its
column difference and its adjoint restrict to the semantic difference. -/
theorem reflect_intertwines_of_columns {d w s t : ℕ}
    (T : Matrix (Fin w) (Fin d) ℂ) (J B : Matrix (Fin d) (Fin s) ℂ)
    (Jp Bp : Matrix (Fin w) (Fin t) ℂ) (C : Matrix (Fin t) (Fin s) ℂ)
    (forward : (Jp - Bp) * C = T * (J - B))
    (backward : (Jp - Bp)ᴴ * T = C * (J - B)ᴴ) :
    V19ResponseReflection.matrix Jp Bp * T =
      T * V19ResponseReflection.matrix J B := by
  unfold V19ResponseReflection.matrix
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, backward,
    ← Matrix.mul_assoc (Jp - Bp), forward, Matrix.mul_sub T 1, Matrix.mul_one,
    Matrix.mul_assoc T (J - B)]

/-- Match the initialized and response columns separately along the same
physical embedding. -/
theorem reflect_intertwines_via_input {d w s t : ℕ}
    (T : Matrix (Fin w) (Fin d) ℂ) (J B : Matrix (Fin d) (Fin s) ℂ)
    (Jp Bp : Matrix (Fin w) (Fin t) ℂ) (K : Matrix (Fin t) (Fin s) ℂ)
    (hJ : Jp * K = T * J) (hB : Bp * K = T * B)
    (hJstar : Jpᴴ * T = K * Jᴴ) (hBstar : Bpᴴ * T = K * Bᴴ) :
    V19ResponseReflection.matrix Jp Bp * T =
      T * V19ResponseReflection.matrix J B := by
  apply reflect_intertwines_of_columns T J B Jp Bp K
  · rw [Matrix.sub_mul, hJ, hB, Matrix.mul_sub]
  · simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, hJstar, hBstar, Matrix.mul_sub]

/-- Reflect in the physical image of the original input and response
columns, using the same embedding for the entire operator. -/
theorem reflect_intertwines {d w s : ℕ}
    (T : Matrix (Fin w) (Fin d) ℂ) (J B : Matrix (Fin d) (Fin s) ℂ)
    (hT : Tᴴ * T = 1) :
    V19ResponseReflection.matrix (T * J) (T * B) * T =
      T * V19ResponseReflection.matrix J B := by
  apply reflect_intertwines_of_columns T J B _ _ 1
  · rw [Matrix.mul_one, Matrix.mul_sub]
  · rw [← Matrix.mul_sub, Matrix.conjTranspose_mul, Matrix.mul_assoc, hT,
      Matrix.mul_one, Matrix.one_mul]

/-- Concatenate the active and spectator columns in their actual physical
index order. -/
def joined {w s t a : ℕ} (e : Fin s ⊕ Fin t ≃ Fin a)
    (active : Matrix (Fin w) (Fin s) ℂ) (spare : Matrix (Fin w) (Fin t) ℂ) :
    Matrix (Fin w) (Fin a) ℂ :=
  fun i j => (e.symm j).elim (active i) (spare i)

@[simp] theorem joined_active {w s t a : ℕ} (e : Fin s ⊕ Fin t ≃ Fin a)
    (A : Matrix (Fin w) (Fin s) ℂ) (K : Matrix (Fin w) (Fin t) ℂ) (i : Fin w) (j : Fin s) :
    joined e A K i (e (.inl j)) = A i j := by simp [joined]

@[simp] theorem joined_spare {w s t a : ℕ} (e : Fin s ⊕ Fin t ≃ Fin a)
    (A : Matrix (Fin w) (Fin s) ℂ) (K : Matrix (Fin w) (Fin t) ℂ) (i : Fin w) (j : Fin t) :
    joined e A K i (e (.inr j)) = K i j := by simp [joined]

private theorem joined_sub {w s t a : ℕ} (e : Fin s ⊕ Fin t ≃ Fin a)
    (A B : Matrix (Fin w) (Fin s) ℂ) (K L : Matrix (Fin w) (Fin t) ℂ) :
    joined e A K - joined e B L = joined e (A - B) (K - L) := by
  ext i j : 1
  obtain ⟨j, rfl⟩ := e.surjective j
  cases j <;> simp [Matrix.sub_apply]

private theorem joined_gram {w s t a : ℕ} (e : Fin s ⊕ Fin t ≃ Fin a)
    (A : Matrix (Fin w) (Fin s) ℂ) (K : Matrix (Fin w) (Fin t) ℂ) :
    joined e A K * (joined e A K)ᴴ = A * Aᴴ + K * Kᴴ := by
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← e.sum_comp (fun k => joined e A K i k * star (joined e A K j k)), Fintype.sum_sum_type]
  simp only [joined_active, joined_spare]

/-- The spectator columns can carry a second physical copy. Their
orthogonality to the embedded workspace removes their contribution there. -/
theorem reflect_intertwines_with_spectators {d w s t a : ℕ}
    (e : Fin s ⊕ Fin t ≃ Fin a) (T : Matrix (Fin w) (Fin d) ℂ)
    (J B : Matrix (Fin d) (Fin s) ℂ) (K L : Matrix (Fin w) (Fin t) ℂ)
    (hT : Tᴴ * T = 1) (hK : Kᴴ * T = 0) (hL : Lᴴ * T = 0) :
    V19ResponseReflection.matrix (joined e (T * J) K) (joined e (T * B) L) * T =
      T * V19ResponseReflection.matrix J B := by
  have orthogonal : (K - L)ᴴ * T = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, hK, hL, sub_zero]
  have disappear : ((K - L) * (K - L)ᴴ) * T = 0 := by
    rw [Matrix.mul_assoc, orthogonal, Matrix.mul_zero]
  calc
    _ = V19ResponseReflection.matrix (T * J) (T * B) * T := by
      unfold V19ResponseReflection.matrix
      rw [joined_sub, joined_gram, Matrix.sub_mul, Matrix.add_mul, disappear, add_zero,
        ← Matrix.sub_mul]
    _ = _ := reflect_intertwines T J B hT

/-- A common embedding transports the matrix block between any two branch
labels, including when their operations differ. -/
theorem coherent_intertwines {d w : ℕ} (T : Matrix (Fin w) (Fin d) ℂ)
    (physical : Bool → Operator w) (semantic : Bool → Operator d)
    (agree : ∀ b, physical b * T = T * semantic b)
    (a b : Bool) (ρ : Operator d) :
    physical a * (T * ρ * Tᴴ) * (physical b)ᴴ =
      T * (semantic a * ρ * (semantic b)ᴴ) * Tᴴ := by
  have adjoint : Tᴴ * (physical b)ᴴ = (semantic b)ᴴ * Tᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (agree b)
  simp only [Matrix.mul_assoc, adjoint]
  rw [← Matrix.mul_assoc (physical a), agree a]
  simp only [Matrix.mul_assoc]

end
end OwfCommit.V19OpeningCommonLayoutAlgebra
