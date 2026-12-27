import OwfCommit.Machines.WordAlgorithms.Predicate
import OwfCommit.Machines.WordAlgorithms.Sum
import OwfCommit.Arguments.Soundness.SequentialSoundness

/-! Uniform recognition of padded contexts with finitely many exceptional lengths. -/
namespace OwfCommit.ControllerBoundTest

open Filter WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open StackProgramCode (Word)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n j a : X → ℕ} {u : X → Word}

theorem lookup (input : Fits r u) (N : Computes r u (digits n)) (J : Computes r u (digits j))
    (L : ℕ → ℕ → ℕ) (s : Finset (ℕ × ℕ)) :
    Computes r u (digits fun x => if (n x,j x) ∈ s then L (n x) (j x) else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty,ite_false] using number input 0
  | insert p s _ ih =>
    have test := WordAlgorithmPredicate.and input (natEq input N (number input p.1))
      (natEq input J (number input p.2))
    apply (iteWord input test (number input (L p.1 p.2)) ih).output
    intro x
    by_cases e : n x = p.1 ∧ j x = p.2
    · have same : (n x,j x) = p := Prod.ext e.1 e.2
      rw [ite_eq_left e]
      simp only [digits,Finset.mem_insert,same,true_or,ite_true]
      rw [e.1,e.2]
    · have ne : (n x,j x) ≠ p := fun h => e ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
      simp only [digits,e,ite_false,Finset.mem_insert,ne,false_or]

theorem eventually_large {f : ℕ → ℕ} (h : Poly id f) :
    ∀ᶠ n in atTop, f n ≤ 2 ^ n := by
  obtain ⟨c,k,p⟩ := h
  have decay := SequentialSoundness.half_pow_negligible_linear
    (rounds := id) (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [eventually_ge_atTop c,
    (negligible_iff_eventually_lt_inv_pow.mp decay) (k+1)] with n hn low
  change ENNReal.ofReal ((1 / 2 : ℝ) ^ n) < _ at low
  rw [ENNReal.ofReal_pow (by positivity), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat,
    ← ENNReal.inv_pow, ← ENNReal.inv_pow] at low
  have less : (n+1)^(k+1) < 2^n := by exact_mod_cast ENNReal.inv_lt_inv.mp low
  apply le_trans (p n)
  apply le_trans _ less.le
  rw [pow_succ',id_eq]
  exact Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ n))

/-- A uniform comparison with the exponential bound uses a logarithm
on the input length. A fixed finite table accounts for the exceptional
sizes at which the old domain might be larger. -/
theorem gate (input : Fits r u) (N : Computes r u (digits n)) (J : Computes r u (digits j))
    (A : Computes r u (digits a)) (L : ℕ → ℕ → ℕ)
    (clock : Poly n j) (bound : Poly n (fun x => L (n x) (j x))) :
    Checks r u (fun x => a x ≤ max (2 ^ n x) (L (n x) (j x))) := by
  obtain ⟨d,k,h⟩ := bound
  obtain ⟨c,p,w⟩ := clock
  obtain ⟨M,good⟩ := eventually_atTop.1 (eventually_large
    (f := fun i => d*(i+1)^k) ⟨d,k,fun _ => le_rfl⟩)
  let s := (Finset.range M) ×ˢ (Finset.range (c*(M+1)^p+1))
  have T := lookup input N J L s
  have b := natLt input N (WordAlgorithmSum.logTwo input A)
  have small := natLt input T A
  apply transfer (WordAlgorithmPredicate.not input (WordAlgorithmPredicate.and input b small))
  intro x
  rw [Nat.lt_clog_iff_pow_lt Nat.one_lt_two]
  by_cases early : n x < M
  · have e : (n x,j x) ∈ s := by
      rw [Finset.mem_product,Finset.mem_range,Finset.mem_range]
      exact ⟨early,Nat.lt_succ_of_le ((w x).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.succ_le_succ early.le) _)))⟩
    rw [ite_eq_left e]
    omega
  · have lt : L (n x) (j x) ≤ 2 ^ n x := (h x).trans (good (n x) (Nat.le_of_not_lt early))
    split <;> omega

end

end OwfCommit.ControllerBoundTest
