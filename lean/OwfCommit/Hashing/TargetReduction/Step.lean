import OwfCommit.Hashing.TargetReduction.Core
import OwfCommit.Hashing.TargetReduction.Condition
import OwfCommit.Hashing.TargetReduction.Bound

/-! Security of one shrinking step by a single response call. The chosen block and pivot are the only guesses charged in this step. -/
namespace OwfCommit.TargetReductionStep

open TargetReductionMean TargetReductionLinear TargetReductionBucket TargetReductionGap TargetReductionConcentration TargetReductionThreshold TargetReductionProduct TargetReductionCore TargetReductionBound
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v r d T n B : ℕ} (g : Bits v → Bits v)

def trial (r d T : ℕ) : Trial v (Key v r d T) (Bits d) (Bits (d-1)) (Fin T × Fin v) where
  eval := step g
  edit ij y k x := (k.1,Function.update k.2 ij.1
    (force ij.2 (g (expand k.1.1 x ij.1)) y (k.2 ij.1)))
  read ij k z := expand k.1.1 z ij.1

def paid (k : Key v r d T) (x z : Bits d) (i : Fin T) : Prop :=
  hash g (k.2 i) (expand k.1.1 x i) = hash g (k.2 i) (expand k.1.1 z i) ∧
    Hard g r (expand k.1.1 x i) (expand k.1.1 z i)

variable {C : Type} [Fintype C] (p : Law (Key v r d T) C)
  (z : Key v r d T → C → Bits d) (x : Bits d)

theorem row (i : Fin T) (c : C) :
    avg (fun k => mark (paid g k x (z k c) i) * p.w k c) ≤
      ∑ j, avg (fun u => avg (fun k =>
        let k' := (trial g r d T).edit (i,j) (g u) k x
        mark (g ((trial g r d T).read (i,j) k' (z k' c)) = g u) * p.w k' c)) := by
  let ctx := Start v d T × EndKey r d T
  have h := avg_mono fun a : ctx => TargetReductionCondition.rows g (expand a.1 x i) i
    (fun M : Keys v r T => expand a.1 (z (a,M) c) i) (fun M => p.w (a,M) c)
    (fun _ => p.pos _ _)
  rw [avg_pair]
  apply h.trans_eq
  rw [avg_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [avg_comm]
  apply avg_congr
  intro u
  conv_rhs => rw [avg_pair]
  rfl

theorem all_rows :
    (∑ i, avg (fun k => p.chance k (fun c => paid g k x (z k c) i))) ≤
      (trial g r d T).score g p z x := by
  unfold Trial.score
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  simp only [Trial.report,Law.chance,avg_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun c _ => row g p z x i c

theorem secure (sep : Separated g n r B) (positive : 0 < d) (eq : d+B = width v n) :
    (trial g r d (copies v n)).Bound g (6 * rate n) := by
  intro C _ p z x
  unfold Trial.win
  apply le_trans _ (add_le_add (exceptional g (x := x) sep positive eq) (all_rows g p z x))
  rw [← avg_sum,← avg_add]
  apply avg_mono
  intro k
  apply Law.split
  rintro good c ⟨ne,h⟩
  exact cases_of_match g k ne h good

end
end OwfCommit.TargetReductionStep
