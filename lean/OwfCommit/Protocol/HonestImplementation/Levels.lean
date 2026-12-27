import OwfCommit.Trees.HonestTapeCost

/-! Exact counts in a public seven-ary tree. Every node cost is independent of the arbitrary starting ID. -/
namespace OwfCommit.HonestImplementationLevels

open NativeHonestTree NativeTape NativeTape.Reader NativeTreeProtocol ThresholdParameters
open HonestOpening TwoPhaseCommitment
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def levels (v : ℕ → ℕ) (h : ℕ) := ∑ j : Fin (h+1), 7^(h-j.val)*v j.val

@[simp] theorem zero (v : ℕ → ℕ) : levels v 0 = v 0 := by simp [levels]

theorem succ (v : ℕ → ℕ) (h : ℕ) :
    levels v (h+1) = 7*levels v h + v (h+1) := by
  unfold levels
  rw [Fin.sum_univ_castSucc,Finset.mul_sum]
  simp only [Fin.val_last,Fin.val_castSucc,Nat.sub_self,pow_zero,Nat.one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show h+1-j.val = h-j.val+1 by omega,pow_succ]
  ring

def fold (cost : NodeSpec → NodeSpec → ℕ) (leaf : ℕ) : Shape → ℕ
  | .source _ p q => leaf + cost p q
  | .parent _ p q a ch => (∑ i : Fin a, fold cost leaf (ch i)) + cost p q

def value (cost : NodeSpec → NodeSpec → ℕ) (leaf : ℕ)
    (widths : ℕ → NodeSpec × NodeSpec) (j : ℕ) :=
  (if j = 0 then leaf else 0) + cost (widths j).1 (widths j).2

theorem regular (cost : NodeSpec → NodeSpec → ℕ) (leaf : ℕ)
    (widths : ℕ → NodeSpec × NodeSpec) (h start : ℕ) :
    fold cost leaf (Shape.regular widths h start) = levels (value cost leaf widths) h := by
  induction h generalizing start with
  | zero => rw [zero]; rfl
  | succ h ih =>
    rw [Shape.regular,fold,succ]
    simp only [ih,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    simp [value]

theorem total (cost : NodeSpec → NodeSpec → ℕ) (leaf : ℕ)
    (widths : ℕ → NodeSpec × NodeSpec) (h N : ℕ) (p q : NodeSpec) :
    fold cost leaf (Shape.thresholdTree N h (p,q) widths) =
      N * levels (value cost leaf widths) h + cost p q := by
  simp [Shape.thresholdTree,fold,regular]

def seeds (p q : NodeSpec) := p.seedWidth + q.seedWidth

open private OwfCommit.HonestTapeCost.vec_width from OwfCommit.Trees.HonestTapeCost

theorem tape {n : ℕ} (code : Bits n → Message) (s : Shape) :
    (Reader.tree code s).width = fold seeds n s := by
  induction s with
  | source => rfl
  | parent id p q a ch ih =>
    change (vec a (fun i => Reader.tree code (ch i))).width + (p.seedWidth + q.seedWidth) = _
    rw [OwfCommit.HonestTapeCost.vec_width,fold]
    simp only [ih,seeds]

def costJobs (v : NodeSpec → ℕ) (jobs : Jobs) := (jobs.map fun j => v j.2).sum

@[simp] theorem add_cost (v : NodeSpec → ℕ) (l r : Jobs) :
    costJobs v (l ++ r) = costJobs v l + costJobs v r := by simp [costJobs]

theorem flat {a : ℕ} (v : NodeSpec → ℕ) (jobs : Fin a → Jobs) :
    costJobs v (List.ofFn jobs).flatten = ∑ i, costJobs v (jobs i) := by
  induction a with
  | zero => simp [costJobs]
  | succ a ih => rw [List.ofFn_succ,List.flatten_cons,add_cost,Fin.sum_univ_succ,ih]

theorem first (v : NodeSpec → ℕ) (s : Shape) :
    costJobs v (firstSources s ++ firstParents s) = fold (fun p _ => v p) 0 s := by
  induction s with
  | source => simp [costJobs,firstSources,firstParents,fold]
  | parent id p q a ch ih =>
    simp only [firstSources,firstParents,add_cost,flat,fold]
    simp only [add_cost] at ih
    simp only [← ih,Finset.sum_add_distrib]
    simp [costJobs,add_assoc]

theorem second (v : NodeSpec → ℕ) (s : Shape) :
    costJobs v (secondOrder s) = fold (fun _ q => v q) 0 s := by
  induction s with
  | source => simp [costJobs,secondOrder,fold]
  | parent id p q a ch ih =>
    simp only [secondOrder,add_cost,flat,fold,ih]
    simp [costJobs]

def rows (v : NodeSpec) := (rowTape v.challenges v.outputWidth).width

theorem table_cost (jobs : Jobs) : (table jobs).width = costJobs rows jobs := by
  induction jobs with
  | nil => rfl
  | cons j js ih =>
    rcases j with ⟨a,v⟩
    change rows v + (table js).width = _
    rw [ih]
    rfl

end OwfCommit.HonestImplementationLevels
