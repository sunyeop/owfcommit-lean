import OwfCommit.Strings.Cut
import OwfCommit.Strings.Score
import OwfCommit.Opening.TerminalCircuit.Paths

/-! Uniformly selecting a bit position averages the signed opening score
over the same joint law of committed histories and private states.
Indices outside the message range contribute zero. -/
namespace OwfCommit.StringCommitment

open NPStreamGraphScore (scoreMean)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ)

def entry (i : Fin (m n)) (b : Bool) (z : Result A n) : ℝ :=
  (arm P A n z.1 i).score P n (slot P n i.val z.1.1) b z.2.density

/-- Expected signed gap of the joint opening test on the actual transcript,
classical control word and retained quantum state. -/
def gap : ℝ :=
  scoreMean (committed P A n) (fun z => (test P A n z.1 z.2).signedGap P n)

/-- Expected continuation score for a fixed sampled index and challenge.
A padding index contributes zero without conditioning on a real position. -/
def average (b : Bool) (i : Fin (2^indexWidth (m n))) : ℝ :=
  if h : i.val < m n then scoreMean (committed P A n) (entry P A n ⟨i.val,h⟩ b) else 0

private theorem sum_average (b : Bool) :
    (∑ i, average P A n b i) =
      ∑ i, scoreMean (committed P A n) (entry P A n i b) := by
  have le : m n ≤ 2^indexWidth (m n) :=
    (Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two (m n+1))
  symm
  refine Fintype.sum_of_injective (Fin.castLE le) (Fin.castLE_injective le) _ _ ?_ ?_
  · intro i missing
    have out : ¬ i.val < m n := fun h => missing ⟨⟨i.val,h⟩,rfl⟩
    simp [average,out]
  · intro i
    simp [average,i.isLt]

private theorem uniform_average (b : Bool) :
    scoreMean (PMF.uniformOfFintype _) (average P A n b) =
      ((2^indexWidth (m n) : ℕ) : ℝ)⁻¹ * ∑ i, scoreMean (committed P A n) (entry P A n i b) := by
  rw [scoreMean,tsum_fintype,← sum_average]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,Finset.mul_sum]

/-- The same committed outcome is used in every summand of the local
matrix identity. Finite support allows the two sums to be interchanged. -/
theorem avg_gap :
    scoreMean (PMF.uniformOfFintype _) (average P A n false) -
      scoreMean (PMF.uniformOfFintype _) (average P A n true) =
      ((2^indexWidth (m n) : ℕ) : ℝ)⁻¹ * gap P A n := by
  rw [uniform_average,uniform_average,← mul_sub,← Finset.sum_sub_distrib]
  apply congrArg (((2^indexWidth (m n) : ℕ) : ℝ)⁻¹ * ·)
  have fin : (committed P A n).support.Finite := TerminalCircuitPaths.finite _ _ [] _
  have on_support (f : Result A n → ℝ) : scoreMean (committed P A n) f =
      ∑ z ∈ fin.toFinset, (committed P A n z).toReal * f z := by
    apply tsum_eq_sum
    intro z missing
    have zero : committed P A n z = 0 := not_ne_iff.mp fun h =>
      missing (fin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr h))
    simp [zero]
  simp only [gap,on_support,← Finset.sum_sub_distrib,← mul_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.mul_sum]
  exact congrArg ((committed P A n z).toReal * ·) (arm_sum P A n z.1 z.2)

end
end OwfCommit.StringCommitment
