import OwfCommit.Model.PostQuantumOWF
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! The starting dyadic bucket in the threshold grid (Section 5.2). -/

namespace OwfCommit.SourceBucket

noncomputable section

/-- Counting measure normalized by the size of the n-bit source. -/
def uniformMass {n : ℕ} (event : Bits n → Prop) : ℝ := by
  classical exact ((Finset.univ.filter event).card : ℝ) / (2 : ℝ) ^ n

theorem uniformMass_eq_sum {n : ℕ} (event : Bits n → Prop) [DecidablePred event] :
    uniformMass event = ∑ x, if event x then 1 / (2 : ℝ)^n else 0 := by
  classical
  unfold uniformMass
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]
  congr 1
  ext x
  simp

/-- Probability of the image y under a uniform input, including zero for
    strings outside the image. No cardinality assumption on the codomain is needed. -/
def imageMass {n : ℕ} {Y : Type*} (f : Bits n → Y) (y : Y) : ℝ :=
  uniformMass (fun x => f x = y)

def first {n : ℕ} {Y : Type*} (f : Bits n → Y) (t : ℕ) (x : Bits n) : Prop :=
  t = 1 ∨ imageMass f (f x) < 1 / (2 : ℝ) ^ (t-1)

def second {n : ℕ} {Y : Type*} (f : Bits n → Y) (t : ℕ) (x : Bits n) : Prop :=
  1 / (2 : ℝ) ^ t ≤ imageMass f (f x)

private theorem imageMass_ge_atom {n : ℕ} {Y : Type*} (f : Bits n → Y) (x : Bits n) :
    1 / (2 : ℝ)^n ≤ imageMass f (f x) := by
  classical
  unfold imageMass uniformMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm : 0 < (Finset.univ.filter fun z => f z = f x).card :=
    Finset.card_pos.mpr ⟨x, by simp⟩
  exact_mod_cast hm

/-- Assign an input to the first one-based threshold it reaches. In
    particular a mass-one image belongs to bucket 1. -/
private theorem point_in_bucket {n : ℕ} {Y : Type*} (hn : 0 < n) (f : Bits n → Y) (x : Bits n) :
    ∃ j : Fin n, first f (j.val+1) x ∧ second f (j.val+1) x := by
  classical
  let P := fun k : ℕ => second f (k+1) x
  have last : P (n-1) := by
    dsimp [P, second]
    simpa only [show n-1+1=n by omega] using imageMass_ge_atom f x
  have hex : ∃ k, P k := ⟨_, last⟩
  let k := Nat.find hex
  have hk : k ≤ n-1 := Nat.find_min' hex last
  refine ⟨⟨k, by omega⟩, ?_, Nat.find_spec hex⟩
  by_cases h : k = 0
  · exact Or.inl (by simp [h])
  · have hmin : ¬ P (k-1) := Nat.find_min hex (by change k-1 < k; omega)
    right
    change imageMass f (f x) < 1 / (2 : ℝ) ^ (k+1-1)
    have heq : k-1+1 = k := by omega
    simpa [P, second, heq] using hmin

private theorem cover {n : ℕ} {Y : Type*} (f : Bits n → Y) (j : Fin n) (x : Bits n) :
    first f (j.val+1) x ∨ second f (j.val+1) x := by
  by_cases hs : second f (j.val+1) x
  · exact Or.inr hs
  · left; right
    have hp : (2 : ℝ) ^ j.val ≤ 2 ^ (j.val+1) := by
      rw [pow_succ]
      linarith [show 0 ≤ (2:ℝ)^j.val by positivity]
    exact (lt_of_not_ge hs).trans_le (one_div_le_one_div_of_le (by positivity) hp)

/-- The two covering sets at the source and their mass under uniform n-bit
    sampling. The parameter is one-based as in the manuscript. -/
theorem exists_source_threshold {n : ℕ} {Y : Type*} (hn : 0 < n) (f : Bits n → Y) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧ (∀ x, first f t x ∨ second f t x) ∧
      1 / (n : ℝ) ≤ uniformMass (fun x => first f t x ∧ second f t x) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose bucket hbucket using point_in_bucket hn f
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : Fintype.card (Bits n) = 2^n := by simp [Bits]
  have total : Fintype.card (Fin n) • ((2 : ℝ)^n / n) ≤ (Fintype.card (Bits n) : ℝ) := by
    simp [hcard, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn'.ne']
  obtain ⟨j, hj⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card bucket total
  refine ⟨j.val+1, by omega, j.isLt, cover f j, ?_⟩
  have included : (Finset.univ.filter fun x => bucket x = j) ⊆
      (Finset.univ.filter fun x => first f (j.val+1) x ∧ second f (j.val+1) x) := by
    intro x hx
    have heq := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hbucket x⟩
  unfold uniformMass
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    (1 / (n : ℝ)) * 2^n = (2 : ℝ)^n / n := by ring
    _ ≤ _ := hj.trans (Nat.cast_le.mpr (Finset.card_le_card included))
  apply le_of_eq
  congr 2
  ext x
  simp

end
end OwfCommit.SourceBucket
