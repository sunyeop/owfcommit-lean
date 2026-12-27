import OwfCommit.Arguments.Reduction.GridNPLoc
import OwfCommit.Arguments.Reduction.GridNPRule

/-! The public frame and the private certificate are spliced exactly once
in the initial row. Positions beyond the end of the input are blank. -/
namespace OwfCommit.GridNP

open VerifierNetwork WordAlgorithmSlice
noncomputable section

theorem join_start (x : Message) : (joinWords x []).length = start x := by
  rw [joinedLen,start]
  simp
  omega

theorem join_eq (x y : Message) : joinWords x y = joinWords x [] ++ y := by
  simp [joinWords,WordAlgorithmPair.pack]

variable {α : Type} [DecidableEq α] {k : ℕ} (S : System α) (e : α ≃ Fin (k+1))
    {x y : Message} {w fuel : ℕ} {hw : 0 < w} {a : ℕ → Bool}
    (h : Consistent (rule S) (net e x w fuel hw) a)
    (len : y.length = w) (data : ∀ i, i < w → y[i]? = some (a i))

include h len data in
theorem init_coordinate (j : ℕ) (hj : j ≤ fuel) (z : α) :
    a (w + loc e fuel 0 j z) = indicator (S.init ((joinWords x y)[j]?)) z := by
  have small := within e fuel 0 j z (Nat.zero_le _) hj
  have init := h _ small.le
  simp only [net,gate,source,small.ne,ite_false,column_loc e fuel 0 j z hj,
    tag_loc,time_loc e fuel 0 j z hj,ite_true] at init
  rw [join_eq]
  by_cases h₁ : j < start x
  · rw [List.getElem?_append_left (by rwa [join_start])]
    simpa only [h₁,ite_true,rule] using init
  rw [List.getElem?_append_right (by rw [join_start]; omega),join_start]
  by_cases h₂ : j < start x + w
  · have lt : j - start x < w := by omega
    have clip : min (j - start x) (w + loc e fuel 0 j z - 1) = j - start x :=
      min_eq_left (by omega)
    rw [data _ lt]
    simpa only [h₁,h₂,ite_false,ite_true,rule,clip] using init
  · rw [List.getElem?_eq_none (by omega)]
    simpa only [h₁,h₂,ite_false,rule] using init

end
end OwfCommit.GridNP
