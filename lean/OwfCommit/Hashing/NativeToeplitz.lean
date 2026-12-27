import OwfCommit.Trees.NativeHonestTree

/-! Uniform fresh seed bits for the actual padded affine Toeplitz program. -/
namespace OwfCommit.NativeToeplitz

open InteractiveHashing NativeIHSource
open scoped Classical ENNReal
noncomputable section

abbrev Vector (n : ℕ) := Fin n → ZMod 2

private def bit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide

def encode (n : ℕ) : Bits n ≃ Vector n where
  toFun w j := bit (w j)
  invFun r j := bit.symm (r j)
  left_inv w := funext fun j => bit.symm_apply_apply (w j)
  right_inv r := funext fun j => bit.apply_symm_apply (r j)

private theorem bit_xor : ∀ p q : Bool, bit (p.xor q) = bit p + bit q := by decide
private theorem bit_xor_sub : ∀ p q : Bool, bit (p.xor q) = bit p - bit q := by decide
private theorem bit_and : ∀ p q : Bool, bit (p && q) = bit p * bit q := by decide
private theorem zero_or_one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide

private theorem innerProduct_encode {n : ℕ} (x y : Bits n) :
    bit (innerProduct x y) = ∑ j, bit (x j) * bit (y j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [innerProduct, bit_xor, bit_and, ih, Fin.sum_univ_succ]
    rfl

private def coefficient {s : ℕ} (v : Vector s) (i : ℕ) : ZMod 2 :=
  if h : i < s then v ⟨i,h⟩ else 0

private theorem coefficient_add {s : ℕ} (v w : Vector s) (i : ℕ) :
    coefficient (v+w) i = coefficient v i + coefficient w i := by
  by_cases h : i < s <;> simp [coefficient, h]

private theorem coefficient_mul {s : ℕ} (r : ZMod 2) (v : Vector s) (i : ℕ) :
    coefficient (fun j => r * v j) i = r * coefficient v i := by
  by_cases h : i < s <;> simp [coefficient, h]

private def diagonal {u s a : ℕ} (v : Vector s) (d : Vector u) (i : Fin a) : ZMod 2 :=
  ∑ j, coefficient v (i.val + (u-1-j.val)) * d j

private def affine {u s a : ℕ} (v : Vector s) (x : Vector u) (i : Fin a) : ZMod 2 :=
  diagonal v x i + coefficient v (u+a-1+i.val)

private theorem encoded_hash {u s a : ℕ} (seed : Bits s) (x : Bits u) (i : Fin a) :
    encode a (matrixHash seed x) i = affine (encode s seed) (encode u x) i := by
  unfold matrixHash affine diagonal
  change bit ((innerProduct (fun j => if h : i.val + (u-1-j.val) < s
    then seed ⟨i.val + (u-1-j.val),h⟩ else false) x).xor
      (if h : u+a-1+i.val < s then seed ⟨u+a-1+i.val,h⟩ else false)) = _
  rw [bit_xor, innerProduct_encode]
  have eval (j : ℕ) : bit (if h : j < s then seed ⟨j,h⟩ else false) = coefficient (encode s seed) j := by
    by_cases h : j < s <;> simp [h, coefficient, encode, bit]
  simp only [eval]
  rfl

private theorem diagonal_add {u s a : ℕ} (v w : Vector s) (d : Vector u) (i : Fin a) :
    diagonal (v+w) d i = diagonal v d i + diagonal w d i := by
  simp only [diagonal, coefficient_add, add_mul, Finset.sum_add_distrib]

private theorem diagonal_mul {u s a : ℕ} (r : ZMod 2) (v : Vector s) (d : Vector u) (i : Fin a) :
    diagonal (fun j => r * v j) d i = r * diagonal v d i := by
  simp only [diagonal, coefficient_mul, mul_assoc, Finset.mul_sum]

private theorem hash_sub {u s a : ℕ} (seed : Bits s) (x y : Bits u) (i : Fin a) :
    encode a (matrixHash seed x) i - encode a (matrixHash seed y) i =
      diagonal (encode s seed) (encode u x - encode u y) i := by
  rw [encoded_hash, encoded_hash]
  simp only [affine, add_sub_add_right_eq_sub, diagonal, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private def basis {s : ℕ} (k : Fin s) : Vector s := fun j => if j = k then 1 else 0

private theorem coefficient_basis {s : ℕ} (k : Fin s) (i : ℕ) :
    coefficient (basis k) i = if i = k.val then 1 else 0 := by
  by_cases h : i < s
  · simp [coefficient, basis, h, Fin.ext_iff]
  · have ne : i ≠ k.val := fun e => h (e ▸ k.isLt)
    simp [coefficient, h, ne]

private theorem pivot_row {u s a : ℕ} (d : Vector u) (pivot : Fin u) (one : d pivot = 1)
    (first : ∀ l, d l ≠ 0 → pivot ≤ l) (i k : Fin a) (le : k ≤ i)
    (fits : i.val + (u-1-pivot.val) < s) :
    diagonal (basis ⟨i.val + (u-1-pivot.val), fits⟩) d k = if k = i then 1 else 0 := by
  have diagonal_ne (l : Fin u) (later : pivot ≤ l) (different : k ≠ i ∨ l ≠ pivot) :
      k.val + (u-1-l.val) ≠ i.val + (u-1-pivot.val) := by
    have hp := pivot.isLt
    have hl := l.isLt
    have hki : k.val ≤ i.val := le
    have hpl : pivot.val ≤ l.val := later
    rcases different with h | h
    · have h' : k.val ≠ i.val := fun h' => h (Fin.ext h')
      omega
    · have h' : l.val ≠ pivot.val := fun h' => h (Fin.ext h')
      omega
  by_cases eq : k = i
  · subst k
    rw [ite_eq_left rfl, diagonal, Finset.sum_eq_single pivot]
    · simp [coefficient_basis, one]
    · intro l _ off
      by_cases z : d l = 0
      · simp [z]
      · rw [coefficient_basis, ite_eq_right (diagonal_ne l (first l z) (Or.inr off)), zero_mul]
    · simp
  · rw [ite_eq_right eq, diagonal]
    apply Finset.sum_eq_zero
    intro l _
    by_cases z : d l = 0
    · simp [z]
    · simp [coefficient_basis, diagonal_ne l (first l z) (Or.inl eq)]

/-- Solve the output rows in increasing order. For the first nonzero
column, each row has a fresh pivot diagonal that does not affect earlier rows. -/
private theorem diagonal_surjective {u s a : ℕ} (d : Vector u) (nonzero : d ≠ 0)
    (fits : 0 < a → u + 2*a - 1 ≤ s) :
    Function.Surjective (fun seed : Vector s => (diagonal seed d : Vector a)) := by
  intro out
  let support := Finset.univ.filter fun j => d j ≠ 0
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := Function.ne_iff.mp nonzero
  have nonempty : support.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let pivot := support.min' nonempty
  have one : d pivot = 1 := zero_or_one _ (Finset.mem_filter.mp (support.min'_mem nonempty)).2
  have first (l : Fin u) (h : d l ≠ 0) : pivot ≤ l :=
    support.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have solve : ∀ n ≤ a, ∃ seed : Vector s, ∀ i : Fin a, i.val < n → diagonal seed d i = out i := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      intro na
      let i : Fin a := ⟨n, by omega⟩
      have fit : i.val + (u-1-pivot.val) < s := by
        have hi := i.isLt
        have hp := pivot.isLt
        have bound := fits (Nat.zero_lt_of_lt hi)
        omega
      obtain ⟨seed, earlier⟩ := ih (by omega)
      let delta := out i - diagonal seed d i
      refine ⟨seed + fun j => delta * basis ⟨i.val + (u-1-pivot.val),fit⟩ j, ?_⟩
      intro k hk
      have ki : k ≤ i := Nat.le_of_lt_succ hk
      rw [diagonal_add, diagonal_mul, pivot_row d pivot one first i k ki fit]
      by_cases eq : k = i
      · simp [eq, delta]
      · rw [ite_eq_right eq, mul_zero, add_zero, earlier]
        exact lt_of_le_of_ne (show k.val ≤ n from ki) (fun e => eq (Fin.ext e))
  obtain ⟨seed,good⟩ := solve a le_rfl
  exact ⟨seed, funext fun i => good i i.isLt⟩

private def diagonalMap {u s a : ℕ} (d : Vector u) : Vector s →+ Vector a where
  toFun seed := diagonal seed d
  map_zero' := by funext i; simp [diagonal, coefficient]
  map_add' v w := funext (diagonal_add v w d)

/-- Surjectivity of an additive map gives equal-sized fibers because
translation by a preimage carries any one fiber onto any other. -/
private theorem fiber_count {A B : Type} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (surj : Function.Surjective f) (b : B) :
    (∑ x, if f x = b then (1 : ℝ) else 0) = (Fintype.card A : ℝ) / Fintype.card B := by
  let count (y : B) : ℝ := ∑ x, if f x = y then 1 else 0
  have same (y : B) : count y = count b := by
    obtain ⟨t, ht⟩ := surj (y-b)
    let trans : A ≃ A := ⟨(· + t), (· - t), fun x => add_sub_cancel_right x t,
      fun x => sub_add_cancel x t⟩
    have sameFiber (x : A) : f (trans x) = y ↔ f x = b := by
      change f (x + t) = y ↔ _
      rw [map_add, ht]
      constructor <;> intro h
      · exact add_right_cancel (h.trans (by abel : y = b + (y-b)))
      · rw [h]; abel
    change (∑ x, if f x = y then (1 : ℝ) else 0) = _
    rw [← trans.sum_comp (fun x => if f x = y then (1 : ℝ) else 0)]
    simp only [sameFiber, count]
  have total : (∑ y, count y) = (Fintype.card A : ℝ) := by
    unfold count
    rw [Finset.sum_comm]
    simp [eq_comm]
  simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  exact (eq_div_iff (by positivity : (Fintype.card B : ℝ) ≠ 0)).mpr (by rwa [mul_comm])

private def difference {u s a : ℕ} (x y : Bits u) (seed : Bits s) : Vector a :=
  diagonal (encode s seed) (encode u x - encode u y)

private theorem matrix_eq_iff {u s a : ℕ} (x y : Bits u) (seed : Bits s) :
    (matrixHash seed x : Bits a) = matrixHash seed y ↔ difference (a := a) x y seed = 0 := by
  constructor
  · intro eq
    funext i
    rw [difference, ← hash_sub, eq, sub_self]
    rfl
  · intro eq
    apply (encode a).injective
    funext i
    exact sub_eq_zero.mp ((hash_sub seed x y i).trans (congrFun eq i))

private theorem difference_count {u s a : ℕ} (fits : 0 < a → u+2*a-1 ≤ s)
    {x y : Bits u} (distinct : x ≠ y) (value : Vector a) :
    (∑ seed : Bits s, if difference x y seed = value then (1 : ℝ) else 0) =
      (Fintype.card (Bits s) : ℝ) / Fintype.card (Bits a) := by
  let d := encode u x - encode u y
  have nonzero : d ≠ 0 := fun eq => distinct ((encode u).injective (sub_eq_zero.mp eq))
  have onto : Function.Surjective (diagonalMap (s := s) (a := a) d) :=
    diagonal_surjective d nonzero fits
  calc
    _ = ∑ seed : Vector s, if diagonalMap (s := s) d seed = value then (1 : ℝ) else 0 :=
      (Equiv.sum_comp (encode s) (fun seed => if diagonalMap (s := s) d seed = value
        then (1 : ℝ) else 0))
    _ = (Fintype.card (Vector s) : ℝ) / Fintype.card (Vector a) := by
      refine Eq.trans (Finset.sum_congr rfl ?_) (fiber_count _ onto value)
      intro seed _
      by_cases h : diagonalMap (s := s) d seed = value <;> simp [h]
    _ = _ := by rw [Fintype.card_congr (encode s), Fintype.card_congr (encode a)]

/-- The output fiber count includes every padded seed and also covers an
empty output, for which there is a single fiber. -/
theorem uniformCollisions {u s a : ℕ} (fits : 0 < a → u+2*a-1 ≤ s) :
    SeededTreeHiding.UniformCollisions (matrixHash (u := u) (a := a) (s := s)) := by
  intro x y distinct
  simp only [matrix_eq_iff]
  exact difference_count fits distinct (0 : Vector a)

private theorem uniform_of_count {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → B) (count : ∀ y, (∑ x, if f x = y then (1 : ℝ) else 0) =
      (Fintype.card A : ℝ) / Fintype.card B) :
    (PMF.uniformOfFintype A).map f = PMF.uniformOfFintype B := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · have realTerm (x : A) : (if y = f x then PMF.uniformOfFintype A x else 0).toReal =
        (if f x = y then (1 : ℝ) else 0) * (Fintype.card A : ℝ)⁻¹ := by
        by_cases h : f x = y
        · simp [h, PMF.uniformOfFintype_apply]
        · simp [h, Ne.symm h]
    calc
      _ = ∑ x, (if f x = y then (1 : ℝ) else 0) * (Fintype.card A : ℝ)⁻¹ :=
        Finset.sum_congr rfl (fun x _ => realTerm x)
      _ = _ := by
        rw [← Finset.sum_mul, count, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        field_simp
  · intro x _
    split
    · exact PMF.apply_ne_top _ _
    · simp

/-- Every difference word has its uniform point probability when the two
inputs differ. The seed distribution is over the original padded tape. -/
theorem differenceLaw {u s a : ℕ} (fits : 0 < a → u+2*a-1 ≤ s) {x y : Bits u} (distinct : x ≠ y) :
    (PMF.uniformOfFintype (Bits s)).map
      (fun seed (i : Fin a) => (matrixHash seed x i).xor (matrixHash seed y i)) =
        PMF.uniformOfFintype (Bits a) := by
  apply uniform_of_count
  intro word
  have corresponding (seed : Bits s) :
      (fun i : Fin a => (matrixHash seed x i).xor (matrixHash seed y i)) = word ↔
        difference x y seed = encode a word := by
    have encoded : encode a (fun i : Fin a => (matrixHash seed x i).xor (matrixHash seed y i)) =
        difference x y seed := by
      funext i
      exact (bit_xor_sub _ _).trans (hash_sub seed x y i)
    rw [← encoded, (encode a).injective.eq_iff]
  simp only [corresponding]
  exact difference_count fits distinct (encode a word)

theorem node (N : NativeHonestTree.NodeSpec) : SeededTreeHiding.UniformCollisions
    (matrixHash (u := N.inputWidth) (a := N.hashWidth) (s := N.seedWidth)) := by
  apply uniformCollisions
  intro _
  have h := N.hashFit
  unfold NativeHonestTree.NodeSpec.seedWidth
  omega

end
end OwfCommit.NativeToeplitz
