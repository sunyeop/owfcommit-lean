import OwfCommit.Hashing.TargetReduction.Adapt

/-! Remove the nonuniform choice of a good parameter. Every row hashes the same input, and the reduction tries a uniformly guessed row. -/
namespace OwfCommit.TargetReductionParallel

open TargetReductionMean TargetReductionBound TargetReductionCondition
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {K X Y I A : Type} [DecidableEq A] {v : ℕ} (t : A → Trial v K X Y I)

def parallel : Trial v (A → K) X (A → Y) (A × I) where
  eval k x a := (t a).eval (k a) x
  edit ai y k x := Function.update k ai.1 ((t ai.1).edit ai.2 y (k ai.1) x)
  read ai k z := (t ai.1).read ai.2 (k ai.1) z

variable [Fintype K] [Nonempty K] [Fintype I] [Fintype A]

theorem secure {g : Bits v → Bits v} {e : ℝ} (a : A) (h : (t a).Bound g e) :
    (parallel t).Bound g e := by
  intro C _ p z x
  have b := (t a).lift g h p z (fun _ => x) (fun k q => Function.update k a q)
    (resample a) (fun _ _ => rfl) (fun _ _ _ => Function.update_idem ..)
    (fun k => k a) (fun _ _ => Function.update_self ..)
  unfold Trial.score
  rw [Fintype.sum_prod_type]
  apply le_trans _ (add_le_add_right
    (Finset.single_le_sum (f := fun j => ∑ i, avg fun u => avg fun k =>
      (parallel t).report g p z x (j,i) (g u) k) (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        avg_pos (fun _ => avg_pos (fun _ => (parallel t).report_nn g p z x _ _ _))))
        (Finset.mem_univ a)) _)
  apply le_trans _ b
  apply avg_mono
  intro k
  exact p.mono k fun _ q => ⟨q.1,congrFun q.2 a⟩

end
end OwfCommit.TargetReductionParallel
