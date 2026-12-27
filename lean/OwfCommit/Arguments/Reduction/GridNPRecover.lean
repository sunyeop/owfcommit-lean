import OwfCommit.Arguments.Reduction.GridNPInit

/-! Every consistent wire assignment recovers the deterministic execution.
Only positions j+t ≤ fuel are needed. The right boundary cannot influence
the upper left output cell. -/
namespace OwfCommit.GridNP

open VerifierNetwork WordAlgorithmSlice
noncomputable section

variable {α : Type} [DecidableEq α] {k : ℕ} (S : System α) (e : α ≃ Fin (k+1))
    {x y : Message} {w fuel : ℕ} {hw : 0 < w} {a : ℕ → Bool}
    (h : Consistent (rule S) (net e x w fuel hw) a)
    (len : y.length = w) (data : ∀ i, i < w → y[i]? = some (a i))

omit [DecidableEq α] in
theorem advance_port (x : Message) (w fuel : ℕ) (hw : 0 < w) (t j : ℕ) (z : α)
    (bound : j+(t+1) ≤ fuel) (d : Direction) (u : α) :
    (net e x w fuel hw).port (loc e fuel (t+1) j z) (d,u) =
      w + loc e fuel t (neighbour j d) u := by
  have hj : j ≤ fuel := by omega
  have small := within e fuel (t+1) j z (by omega) hj
  have hnear := near j d
  have prior := loc_before e fuel t j z (neighbour j d) u (by omega)
  simp only [net,source,small.ne,ite_false,column_loc e fuel _ j z hj,
    time_loc e fuel _ j z hj,Nat.succ_ne_zero,Nat.add_sub_cancel]
  exact min_eq_left (by omega)

include h len data in
theorem cell (t j : ℕ) (bound : j+t ≤ fuel) (z : α) :
    a (w + loc e fuel t j z) = indicator (evolve S (joinWords x y) t j) z := by
  induction t generalizing j z with
  | zero => exact init_coordinate S e h len data j bound z
  | succ t ih =>
    let n := net e x w fuel hw
    let i := loc e fuel (t+1) j z
    let bits := fun p => a (n.port i p)
    have full (d : Direction) :
        extract (S.init none) bits d = evolve S (joinWords x y) t (neighbour j d) := by
      apply extract_eq
      intro u
      dsimp only [bits,n,i]
      rw [advance_port e x w fuel hw t j z bound d u]
      have near' := near j d
      exact ih _ (by omega) _
    have hj : j ≤ fuel := by omega
    have small := within e fuel (t+1) j z (by omega) hj
    have kind : n.kind i = .advance z (j == 0) := by
      simp only [n,i,net,gate,small.ne,ite_false,column_loc e fuel _ j z hj,
        tag_loc,time_loc e fuel _ j z hj,Nat.succ_ne_zero]
    change a (n.width+i) = _
    rw [h i small.le,kind]
    change rule S (.advance z (j == 0)) bits = _
    simp only [rule,full,neighbour,evolve]

include h len data in
theorem output :
    a (w + gridSize k fuel) = S.answer (evolve S (joinWords x y) fuel 0) := by
  let n := net e x w fuel hw
  let bits := fun p => a (n.port (gridSize k fuel) p)
  have final : extract (S.init none) bits .here = evolve S (joinWords x y) fuel 0 := by
    apply extract_eq
    intro z
    have small := within e fuel fuel 0 z le_rfl (Nat.zero_le _)
    have address : n.port (gridSize k fuel) (.here,z) = w + loc e fuel fuel 0 z := by
      simp only [n,net,source,ite_true]
      exact min_eq_left (by omega)
    dsimp only [bits]
    rw [address]
    exact cell S e h len data _ _ (by omega) _
  have kind : n.kind (gridSize k fuel) = .output := by simp [n,net,gate]
  change a (n.width + gridSize k fuel) = _
  rw [h (gridSize k fuel) le_rfl,kind]
  exact congrArg S.answer final

end
end OwfCommit.GridNP
