import OwfCommit.Simulation.GraphSimulation
import Mathlib.GroupTheory.Perm.Fin

/-!
# Sampling vertex permutations from a bounded bit tape

A trial accepts a binary rank below the number of permutations. With the identity as fallback
after `t` trials, the expectation of every score in the unit interval differs from its
uniform mean by at most `2^(-t)`.
-/
namespace OwfCommit.PermutationDecoder

open PermutationSampling HamiltonianProtocol
open scoped ENNReal

/-- Unrank by choosing the image of zero and recursively permuting the
    other vertices. Each level divides the rank into two finite indices. -/
def unrank : (h : ℕ) → Fin h.factorial ≃ Relabeling h
  | 0 => { toFun := fun _ => Equiv.refl _
           invFun := fun _ => (0 : Fin 1)
           left_inv := fun _ => Subsingleton.elim (α := Fin 1) _ _
           right_inv := fun _ => Equiv.ext fun i => i.elim0 }
  | h + 1 => (finCongr (Nat.factorial_succ h)).trans
      (finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) (unrank h)).trans
        Equiv.Perm.decomposeFin.symm))

/-- Convert a fixed-width random tape to its binary index. -/
def binary : (w : ℕ) → Bits w ≃ Fin (2 ^ w)
  | 0 => Equiv.ofUnique (Fin 0 → Bool) (Fin 1)
  | w + 1 => (Fin.consEquiv fun _ : Fin (w+1) => Bool).symm.trans
      ((Equiv.prodCongr finTwoEquiv.symm (binary w)).trans
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))))

theorem map_uniform {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro a ha
    have h : x ≠ e a := fun hh => ha (e.eq_symm_apply.mpr hh.symm)
    simp [h]

noncomputable def fromBits (h : ℕ) : ℕ → PMF (Relabeling h)
  | 0 => PMF.pure (Equiv.refl _)
  | trials + 1 =>
    let w := Nat.clog 2 h.factorial
    (PMF.uniformOfFintype (Bits w)).bind fun tape =>
      let i := binary w tape
      if hi : i.val < h.factorial then PMF.pure (unrank h ⟨i.val, hi⟩)
      else fromBits h trials

theorem fromBits_law (h trials : ℕ) :
    fromBits h trials = samplePermutation (unrank h) (Equiv.refl _) trials := by
  induction trials with
  | zero => simp [fromBits, samplePermutation, sample, PMF.pure_map]
  | succ t ih =>
    let w := Nat.clog 2 h.factorial
    have heq := map_uniform (binary w)
    rw [fromBits, samplePermutation, sample, PMF.map_bind]
    change _ = (PMF.uniformOfFintype (Fin (2 ^ w))).bind _
    rw [← heq]
    erw [PMF.bind_map]
    apply congrArg (PMF.bind (PMF.uniformOfFintype (Bits w)))
    funext tape
    change (if hi : (binary w tape).val < h.factorial then PMF.pure (unrank h ⟨_,hi⟩) else fromBits h t) =
      (if hi : (binary w tape).val < h.factorial then PMF.pure ⟨_,hi⟩
       else sample ((unrank h).symm (Equiv.refl _)) t).map (unrank h)
    split <;> simp_all [samplePermutation, PMF.pure_map]

/-- At most this many random bits are read, including the path on which
    every trial rejects. The fallback permutation requires no randomness. -/
theorem bits_bound (h trials : ℕ) : trials * Nat.clog 2 h.factorial ≤ trials * h^2 := by
  apply Nat.mul_le_mul_left
  apply Nat.clog_le_of_le_pow
  calc
    h.factorial ≤ h ^ h := Nat.factorial_le_pow h
    _ ≤ (2 ^ h) ^ h := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
    _ = _ := by rw [← pow_mul, pow_two]

theorem score_bound (h trials : ℕ) (score : Relabeling h → ℝ) (hs : ∀ π, score π ∈ Set.Icc 0 1) :
    |expectation (fromBits h trials) score -
      expectation (PMF.uniformOfFintype (Relabeling h)) score| ≤ (1/2 : ℝ)^trials := by
  let : NeZero h.factorial := ⟨(Nat.factorial_pos h).ne'⟩
  rw [fromBits_law]
  exact abs_expectation_permutation_sub_uniform_le (unrank h) _ _ _ hs

/-- Use the same bounded binary sampler for every evaluated input. -/
def evaluation {P n X d r} (G : MatrixGuess.Game P n X.vertices d r)
    (hg : G.graph = X.graph) (hw : orderedCycle G.order = X.witness) : GraphSimulation.Evaluation P n X where
  privateDim := d
  refDim := r
  game := G
  graph_eq := hg
  witness_eq := hw
  N := X.vertices.factorial
  pos := ⟨(Nat.factorial_pos _).ne'⟩
  decode := unrank X.vertices
  fallback := Equiv.refl _

end OwfCommit.PermutationDecoder
