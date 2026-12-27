import OwfCommit.Extraction.SuccessBound.Labels

/-! Partition and witness properties of the final joint measurement.
All comparisons are against its actual outcome weights, allowing
several hidden outcomes to report the same pair. -/
namespace OwfCommit.ExtractionBoundEvents

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open CHVRelationGame CHVJointOutput ExtractionBoundMass
open ExtractionBoundTrace
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {q k d : ℕ} {W R : Type} (rel : Bits q → W → Bool)
  (L : Bits k → Bits q)

def matchesPair (x y : Bits q) (p : PairReport (Bits q) W) :=
  p.any fun a => decide (a.1.1 = x ∧ a.2.1 = y)

def hit (x y : Bits q) (p : PairReport (Bits q) W) :=
  wins rel p && matchesPair x y p

def missing (p : PairReport (Bits q) W) :=
  wins rel p && !(decide (∃ u v, matchesPair (L u) (L v) p = true))

theorem hit_info {x y : Bits q} {p : PairReport (Bits q) W} (h : hit rel x y p = true) :
    x ≠ y ∧ (extract x p).any (rel x) = true ∧ (extract y p).any (rel y) = true := by
  rcases p with _ | ⟨⟨z,w⟩,⟨t,v⟩⟩
  · contradiction
  simp only [hit,wins,matchesPair,Bool.and_eq_true,decide_eq_true_eq,Option.any_some] at h
  obtain ⟨⟨⟨hn,hw⟩,hv⟩,rfl,rfl⟩ := h
  simp [extract,hn,hw,hv]

theorem hit_unique (hinj : Function.Injective L) {p : PairReport (Bits q) W} {u v a b : Bits k}
    (h : hit rel (L u) (L v) p = true) (g : hit rel (L a) (L b) p = true) :
    u = a ∧ v = b := by
  cases p with
  | none => contradiction
  | some p =>
    simp only [hit,matchesPair,Bool.and_eq_true,Option.any_some,decide_eq_true_eq] at h g
    exact ⟨hinj (h.2.1.symm.trans g.2.1),hinj (h.2.2.symm.trans g.2.2)⟩

theorem partition (hinj : Function.Injective L) (p : PairReport (Bits q) W) (a : ℝ) :
    (∑ u, ∑ v, if hit rel (L u) (L v) p then a else 0) +
      (if missing rel L p then a else 0) = if wins rel p then a else 0 := by
  by_cases good : wins rel p = true
  · by_cases present : ∃ u v, matchesPair (L u) (L v) p = true
    · have hm : missing rel L p = false := by simp [missing,present]
      obtain ⟨u,v,h⟩ := present
      have ok : hit rel (L u) (L v) p = true := Bool.and_eq_true _ _ |>.mpr ⟨good,h⟩
      have unique (s t : Bits k) : hit rel (L s) (L t) p = true ↔ s = u ∧ t = v := by
        constructor
        · exact fun h => hit_unique rel L hinj h ok
        · rintro ⟨rfl,rfl⟩
          exact ok
      simp only [unique,ite_and,hm,good,Bool.false_eq_true,↓reduceIte, add_zero]
      simp
    · have hm : missing rel L p = true := by simp [missing,present,good]
      push Not at present
      simp [hit,good,present,hm]
  · simp [hit,missing,Bool.eq_false_iff.mpr good]

theorem coarse_score (M : Measurement R d) (f : R → Bool) (ρ : Operator d) :
    score (M.coarse f) ρ = ∑ o, if f (M.report o) then score (M.effect o) ρ else 0 := by
  rw [Measurement.coarse, score_sum]
  apply Finset.sum_congr rfl
  intro o _
  split <;> simp

variable (M : Measurement R d) (enc : R → PairReport (Bits q) W)

def test (u v : Bits k) := M.coarse fun a => hit rel (L u) (L v) (enc a)

theorem sum_test (hinj : Function.Injective L) (ρ : Operator d)
    (support : score (M.coarse fun a => missing rel L (enc a)) ρ = 0) :
    ∑ u, ∑ v, score (test rel L M enc u v) ρ =
      score (M.coarse fun a => wins rel (enc a)) ρ := by
  rw [← add_zero (∑ u, ∑ v, score (test rel L M enc u v) ρ),← support]
  simp only [test,coarse_score]
  conv_lhs =>
    enter [1,2,u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => partition rel L hinj (enc (M.report o)) _

theorem test_right (hinj : Function.Injective L) (v : Bits k) {ρ : Operator d} (hρ : ρ.PosSemidef) :
    ∑ u, score (test rel L M enc u v) ρ ≤
      score (M.coarse fun a => (extract (L v) (enc a)).any (rel (L v))) ρ := by
  simp only [test,coarse_score]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro o _
  have pos := score_pos (M.positive o) hρ
  by_cases occurs : ∃ u, hit rel (L u) (L v) (enc (M.report o)) = true
  · obtain ⟨u,h⟩ := occurs
    rw [Finset.sum_eq_single u]
    · rw [ite_eq_left h,ite_eq_left (hit_info rel h).2.2]
    · intro a _ ha
      exact ite_eq_right fun g => ha (hit_unique rel L hinj g h).1
    · simp
  · push Not at occurs
    simp [occurs]
    split
    · exact pos
    · exact le_rfl

theorem test_left (hinj : Function.Injective L) (v : Bits k) (x : Bits q)
    {ρ : Operator d} (hρ : ρ.PosSemidef) :
    (∑ u, if L u = x then score (test rel L M enc u v) ρ else 0) ≤
      score (M.coarse fun a => (extract x (enc a)).any (rel x)) ρ := by
  by_cases h : ∃ u, L u = x
  · obtain ⟨u,rfl⟩ := h
    simp only [hinj.eq_iff,Finset.sum_ite_eq', Finset.mem_univ,↓reduceIte]
    simp only [test, coarse_score]
    apply Finset.sum_le_sum
    intro o _
    split
    next ok => rw [ite_eq_left (hit_info rel ok).2.1]
    next =>
      split
      · exact score_pos (M.positive o) hρ
      · exact le_rfl
  · push Not at h
    simp only [h,↓reduceIte,Finset.sum_const_zero]
    exact score_pos (coarse_pos _ _) hρ

end
end OwfCommit.ExtractionBoundEvents
