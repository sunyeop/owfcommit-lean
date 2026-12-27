import OwfCommit.Hashing.TargetReduction.Adapt

/-! Repeated one-bit compression with a fresh key at each time. Resampling the key at i leaves the two inputs to the ith compression fixed whenever their prefixes are fixed. -/
namespace OwfCommit.TargetReductionChain

open TargetReductionMean TargetReductionBound TargetReductionCondition
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v m L : ℕ} {K I : Type} (t : Trial v K (Bits (m+1)) (Bits m) I)

abbrev Word (m L : ℕ) := Bits m × Bits L

def path (k : Fin L → K) (x : Word m L) : ℕ → Bits m
  | 0 => x.1
  | s+1 => if h : s < L then
      t.eval (k ⟨s,h⟩) (Fin.cons (x.2 ⟨s,h⟩) (path k x s))
    else path k x s

def arg (k : Fin L → K) (x : Word m L) (i : Fin L) : Bits (m+1) :=
  Fin.cons (x.2 i) (path t k x i.val)

theorem at_time (k : Fin L → K) (x : Word m L) (i : Fin L) :
    path t k x (i.val+1) = t.eval (k i) (arg t k x i) := by
  rw [path,dite_eq_left i.isLt]
  rfl

theorem prior (k : Fin L → K) (x : Word m L) (i : Fin L) (q : K) :
    ∀ s ≤ i.val, path t (Function.update k i q) x s = path t k x s := by
  intro s
  induction s with
  | zero => exact fun _ => rfl
  | succ s ih =>
    intro h
    let j : Fin L := ⟨s, by omega⟩
    have ne : j ≠ i := by intro e; have := congrArg Fin.val e; dsimp [j] at this; omega
    rw [at_time t _ x j,at_time t k x j,Function.update_of_ne ne]
    unfold arg
    rw [ih (show j.val ≤ i.val by change s ≤ _; omega)]

theorem stable (k : Fin L → K) (x : Word m L) (i : Fin L) (q : K) :
    arg t (Function.update k i q) x i = arg t k x i := by
  rw [arg,prior t k x i q i.val le_rfl]
  rfl

def chain (L : ℕ) : Trial v (Fin L → K) (Word m L) (Bits m) (Fin L × I) where
  eval k x := path t k x L
  edit ij y k x := Function.update k ij.1 (t.edit ij.2 y (k ij.1) (arg t k x ij.1))
  read ij k z := t.read ij.2 (k ij.1) (arg t k z ij.1)

theorem project (k : Fin L → K) (x z : Word m L) (h : (chain t L).collides k x z) :
    ∃ i, t.collides (k i) (arg t k x i) (arg t k z i) := by
  by_contra! fail
  have prior_eq : ∀ s ≤ L, path t k z s = path t k x s →
      z.1 = x.1 ∧ ∀ i : Fin L, i.val < s → z.2 i = x.2 i := by
    intro s
    induction s with
    | zero => exact fun _ a => ⟨a,fun _ p => (Nat.not_lt_zero _ p).elim⟩
    | succ s ih =>
      intro fit same
      let i : Fin L := ⟨s,fit⟩
      rw [at_time t k z i,at_time t k x i] at same
      have eq : arg t k x i = arg t k z i := by
        by_contra d
        exact fail i ⟨d,same⟩
      have tail := congrArg Fin.tail eq
      simp only [arg,Fin.tail_cons] at tail
      have bit := congrFun eq 0
      simp only [arg,Fin.cons_zero] at bit
      obtain ⟨first,rest⟩ := ih (by omega) tail.symm
      refine ⟨first,fun j hj => ?_⟩
      by_cases p : j = i
      · exact p ▸ bit.symm
      have ne : j.val ≠ s := fun e => p (Fin.ext e)
      exact rest j (by omega)
  obtain ⟨first,rest⟩ := prior_eq L le_rfl h.2
  exact h.1 (Prod.ext first (funext fun i => rest i i.isLt)).symm

variable [Fintype K] [Nonempty K] [Fintype I]

theorem secure {g : Bits v → Bits v} {e : ℝ} (h : t.Bound g e) (L : ℕ) :
    (chain t L).Bound g (L*e) := by
  intro C _ p z x
  let hit (k : Fin L → K) (i : Fin L) (c : C) :=
    t.collides (k i) (arg t k x i) (arg t k (z k c) i)
  have each (i : Fin L) :
      avg (fun k => p.chance k (hit k i)) ≤
        e + ∑ j, avg (fun u => avg (fun k => (chain t L).report g p z x (i,j) (g u) k)) := by
    exact t.lift g h p (fun k c => arg t k (z k c) i) (fun k => arg t k x i)
      (fun k q => Function.update k i q) (resample i) (fun k q => stable t k x i q)
      (fun _ _ _ => Function.update_idem ..) (fun k => k i) (fun _ _ => Function.update_self ..)
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at bound
  unfold Trial.win Trial.score
  rw [Fintype.sum_prod_type]
  apply le_trans _ bound
  rw [← avg_sum]
  apply avg_mono
  intro k
  exact p.union k fun c => project t k x (z k c)

end
end OwfCommit.TargetReductionChain
