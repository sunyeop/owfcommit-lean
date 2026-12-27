import OwfCommit.Hashing.TargetReduction.Linear

/-! Two finite set bounds for the input and output transformations of a hash. The candidate can depend arbitrarily on every key. -/
namespace OwfCommit.TargetReductionSparse

open TargetReductionMean TargetReductionLinear
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X Y Z K J : Type} [Fintype X] [Fintype Y] [Nonempty Y]
  [Fintype K] [Nonempty K] [Fintype J] [Nonempty J]

structure Independent (p : K → X → Y) : Prop where
  single : ∀ x (f : Y → ℝ), avg (fun k => f (p k x)) = avg f
  pair : ∀ {x z}, x ≠ z → ∀ (f : Y → Y → ℝ),
    avg (fun k => f (p k x) (p k z)) = avg (fun u => avg (f u))

def Near (R : Y → Y → Prop) (q : X → Y) (x : X) : Prop :=
  ∃ z, x ≠ z ∧ R (q x) (q z)

variable {p : K → X → Y}

omit [Fintype X] [Nonempty K] in
theorem capped {L : ℝ} (hl : 0 ≤ L) (R : Y → Y → Prop)
    (h : Independent p) (x z : X) :
    avg (fun k => mark (x ≠ z ∧ R (p k x) (p k z) ∧ count (R (p k x)) ≤ L)) ≤
      L / (Fintype.card Y : ℝ) := by
  by_cases d : x = z
  · exact avg_pos_zero d
  rw [h.pair d (fun u w => mark (x ≠ z ∧ R u w ∧ count (R u) ≤ L))]
  have card : 0 < (Fintype.card Y : ℝ) := by positivity
  apply avg_upper
  intro u
  by_cases b : count (R u) ≤ L
  · simp only [d,ne_eq,not_false_eq_true,and_true,true_and,b]
    exact div_le_div_of_nonneg_right b card.le
  · simp only [b,and_false,mark_no (not_false),avg_const]
    exact div_nonneg hl card.le
where
  avg_pos_zero (d : x = z) : avg (fun k => mark (x ≠ z ∧ R (p k x) (p k z) ∧ count (R (p k x)) ≤ L)) ≤
      L / (Fintype.card Y : ℝ) := by
    simp only [d,ne_eq,not_true_eq_false,false_and,mark_no (not_false)]
    simp [avg,div_nonneg hl]

omit [Nonempty K] in
theorem sparse_hit {L : ℝ} (hl : 0 ≤ L) (R : Y → Y → Prop)
    (h : Independent p) (x : X) :
    avg (fun k => mark (Near R (p k) x)) ≤
      avg (fun y => mark (L < count (R y))) + (Fintype.card X : ℝ) * (L / Fintype.card Y) := by
  let hit (k : K) (z : X) := x ≠ z ∧ R (p k x) (p k z) ∧ count (R (p k x)) ≤ L
  have step (k : K) : mark (Near R (p k) x) ≤ mark (L < count (R (p k x))) +
      ∑ z, mark (hit k z) := by
    by_cases large : L < count (R (p k x))
    · rw [mark_yes large]
      exact le_add_of_le_of_nonneg (mark_le _) (Finset.sum_nonneg fun _ _ => mark_pos _)
    · apply le_add_of_nonneg_of_le (mark_pos _)
      apply mark_union
      rintro ⟨z,d,hz⟩
      exact ⟨z,d,hz,not_lt.mp large⟩
  apply (avg_mono step).trans
  rw [avg_add,avg_sum,h.single x (fun u => mark (L < count (R u)))]
  apply add_le_add_right
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun z _ => capped hl R h x z)

variable [Fintype Z]

def Heavy (G : Y → Z) (L : ℝ) (z : Z) := L ≤ count (fun y => G y = z)

omit [Nonempty Y] in
theorem heavy_count (G : Y → Z) {L : ℝ} (hl : 0 < L) :
    count (Heavy G L) ≤ Fintype.card Y / L := by
  rw [le_div_iff₀ hl,count,Finset.sum_mul]
  calc
    _ ≤ ∑ z, count (fun y => G y = z) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases large : Heavy G L z
      · rw [mark_yes large,one_mul]; exact large
      · rw [mark_no large,zero_mul]; exact Finset.sum_nonneg fun _ _ => mark_pos _
    _ = _ := by
      unfold count
      rw [Finset.sum_comm]
      simp [mark]

def Alias (G : Y → Z) (q : X → Y) {W : Type} (a : Z → W) (x : X) : Prop :=
  ∃ z, G (q z) ≠ G (q x) ∧ a (G (q z)) = a (G (q x))

variable {W : Type} {a : J → Z → W}

def Universal (a : J → Z → W) (t : ℝ) : Prop := ∀ u v, u ≠ v →
  avg (fun j => mark (a j u = a j v)) = t

omit [Fintype Z] in
theorem masked {t : ℝ} (ut : Universal a t) (ht : 0 ≤ t) (P : Prop) (u v : Z) :
    avg (fun j => mark (P ∧ u ≠ v ∧ a j u = a j v)) ≤ mark P * t := by
  by_cases d : u = v
  · have e (j : J) : mark (P ∧ u ≠ v ∧ a j u = a j v) = 0 := mark_no fun q => q.2.1 d
    simp only [e,avg_const]
    exact mul_nonneg (mark_pos _) ht
  simp only [d,ne_eq,not_false_eq_true,true_and,mark_mul,avg_scale,ut u v d,le_refl]

omit [Nonempty Y] in
theorem aliases {t L : ℝ} (ut : Universal a t) (ht : 0 ≤ t) (hl : 0 < L)
    (G : Y → Z) (q : X → Y) (x : X) :
    avg (fun j => mark (Alias G q (a j) x)) ≤
      Fintype.card Y / L * t + count (fun z => ¬ Heavy G L (G (q z))) * t := by
  let v := G (q x)
  let A := fun j u => Heavy G L u ∧ u ≠ v ∧ a j u = a j v
  let B := fun j z => ¬ Heavy G L (G (q z)) ∧ G (q z) ≠ v ∧ a j (G (q z)) = a j v
  have step (j : J) : mark (Alias G q (a j) x) ≤ (∑ u, mark (A j u)) + ∑ z, mark (B j z) := by
    by_cases h : ∃ u, A j u
    · exact le_add_of_le_of_nonneg (mark_union fun _ => h) (Finset.sum_nonneg fun _ _ => mark_pos _)
    · apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => mark_pos _)
      apply mark_union
      rintro ⟨z,d,b⟩
      exact ⟨z,fun c => h ⟨_,c,d,b⟩,d,b⟩
  apply (avg_mono step).trans
  rw [avg_add,avg_sum,avg_sum]
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_right (heavy_count G hl) ht)
    rw [count,Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ => masked ut ht (Heavy G L u) u v
  · rw [count,Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => masked ut ht (¬ Heavy G L (G (q z))) (G (q z)) v

omit [Nonempty Y] in
theorem sparse_alias {t L : ℝ} (ut : Universal a t) (ht : 0 ≤ t) (hl : 0 < L)
    (h : Independent p) (G : Y → Z) (x : X) :
    avg (fun k => avg (fun j => mark (Alias G (p k) (a j) x))) ≤
      Fintype.card Y / L * t +
        (Fintype.card X * avg (fun y => mark (count (fun z => G z = G y) < L))) * t := by
  apply (avg_mono (fun k => aliases ut ht hl G (p k) x)).trans_eq
  rw [avg_add,avg_const,avg_mul]
  conv_lhs =>
    rhs
    lhs
    unfold count
    rw [avg_sum]
  have m (z : X) : avg (fun k => mark (¬ Heavy G L (G (p k z)))) =
      avg (fun y => mark (count (fun u => G u = G y) < L)) := by
    rw [h.single z (fun y => mark (¬ Heavy G L (G y)))]
    simp [Heavy]
  simp only [m,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end
end OwfCommit.TargetReductionSparse
