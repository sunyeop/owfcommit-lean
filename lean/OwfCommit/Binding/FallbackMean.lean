import OwfCommit.Binding.FallbackLaw

/-! Real-valued expectations of selected fallback rows. -/
namespace OwfCommit.FallbackMean

open ThresholdParameters SharedHiding
open scoped Classical ENNReal

noncomputable section

private theorem map_uniform_real {X Y : Type} [Fintype X] [Nonempty X] (f : X → Y) (y : Y) :
    ((PMF.uniformOfFintype X).map f y).toReal = mean (fun x => if f x = y then (1 : ℝ) else 0) := by
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  rw [ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp)]
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = y
  · simp [h]
  · simp [h, Ne.symm h]

/-- Reading a uniformly distributed finite marginal preserves expectations. -/
theorem mean_uniform_map {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (read : X → Y) (law : (PMF.uniformOfFintype X).map read = PMF.uniformOfFintype Y) (score : Y → ℝ) :
    mean (fun x => score (read x)) = mean score := by
  classical
  have point (y : Y) := (map_uniform_real read y).symm.trans (congrArg (fun p : PMF Y => (p y).toReal) law)
  unfold mean at point ⊢
  calc
    _ = ∑ y, ((Fintype.card X : ℝ)⁻¹ * ∑ x, if read x = y then (1 : ℝ) else 0) * score y := by
      simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [ite_mul]
    _ = _ := by
      simp_rw [point, PMF.uniformOfFintype_apply]
      simp [Finset.mul_sum]

private theorem mean_read {X Y : Type} [Fintype X] [Fintype Y] (encode : X → Y)
    (keep : X → Prop) (w : Y → ℝ) :
    mean (fun x => if keep x then w (encode x) else 0) =
      ∑ y, mean (fun x => if encode x = y ∧ keep x then (1 : ℝ) else 0) * w y := by
  unfold mean
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : keep x <;> simp [h, ite_mul]

private theorem mean_read_all {X Y : Type} [Fintype X] [Fintype Y] (encode : X → Y) (w : Y → ℝ) :
    mean (fun x => w (encode x)) =
      ∑ y, mean (fun x => if encode x = y then (1 : ℝ) else 0) * w y := by
  simpa only [ite_true, and_true] using mean_read encode (fun _ => True) w

private theorem weighted_row {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [DecidableEq Z]
    (split : X → Y × Z) (w : Y → ℝ) (b : Z)
    (law : ∀ {V : Type} (obs : Y → V) (v : V),
      ((PMF.uniformOfFintype X).map (fun s => (obs (split s).1,(split s).2)) (v,b)).toReal =
        ((PMF.uniformOfFintype X).map (fun s => obs (split s).1) v).toReal * (Fintype.card Z : ℝ)⁻¹) :
    mean (fun s => if (split s).2 = b then w (split s).1 else 0) =
      mean (fun s => w (split s).1) / Fintype.card Z := by
  let support := Finset.univ.image (fun s : X => (split s).1)
  let observe (z : Y) : Option (↥support) :=
    if hs : z ∈ support then some ⟨z,hs⟩ else none
  let encode (s : X) := observe (split s).1
  let weight (v : Option (↥support)) : ℝ := (v.map fun u => w u.val).getD 0
  have actual (s : X) : weight (encode s) = w (split s).1 := by
    have on : (split s).1 ∈ support := Finset.mem_image_of_mem _ (Finset.mem_univ s)
    simp [weight, encode, observe, on]
  let count : ℝ := Fintype.card Z
  let point (v : Option (↥support)) : ℝ := mean (fun s => @ite ℝ (encode s = v) (Classical.propDecidable _) 1 0)
  let hit (v : Option (↥support)) : ℝ := mean (fun s => @ite ℝ (encode s = v ∧ (split s).2 = b)
    (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)) 1 0)
  have indicator (v : Option (↥support)) : hit v = point v / count := by
    have factor := law observe v
    rw [map_uniform_real, map_uniform_real, ← div_eq_mul_inv] at factor
    refine (mean_congr _ _ (fun s => ?_)).trans factor
    by_cases h : encode s = v ∧ (split s).2 = b
    · have same : (encode s, (split s).2) = (v,b) := Prod.ext h.1 h.2
      exact (ite_eq_left h).trans (ite_eq_left same).symm
    · have ne : (encode s, (split s).2) ≠ (v,b) :=
        fun same => h ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩
      exact (ite_eq_right h).trans (ite_eq_right ne).symm
  calc
    _ = mean (fun s => @ite ℝ ((split s).2 = b) (Classical.propDecidable _) (weight (encode s)) 0) := by
      apply mean_congr
      intro s
      by_cases hs : (split s).2 = b <;> simp only [hs, ite_true, ite_false, actual]
    _ = ∑ v, hit v * weight v :=
      mean_read encode (fun s => (split s).2 = b) weight
    _ = (∑ v, point v * weight v) / count := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      exact (congrArg (· * weight v) (indicator v)).trans (div_mul_eq_mul_div (point v) count (weight v))
    _ = _ := by
      exact congrArg (· / count) ((mean_read_all encode weight).symm.trans (mean_congr _ _ actual))

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))

private abbrev N := (ProtocolGrid.schedule K f).inputPred n+1

/-- The uniform fallback index factors from an arbitrary real row weight
on the other coins, including weights that track abort or a specific view. -/
theorem row (second : Bool) (w : FallbackLaw.Other K f (n := n) → ℝ) (b : Bits (N K f (n := n))) :
    mean (fun s => if (FallbackLaw.split K f h A second s).2 = b then w (FallbackLaw.split K f h A second s).1 else 0) =
      mean (fun s => w (FallbackLaw.split K f h A second s).1) / Fintype.card (Bits (N K f (n := n))) := by
  apply weighted_row (FallbackLaw.split K f h A second) w b
  intro V obs v
  have native := congrArg ENNReal.toReal (FallbackLaw.row K f h A second (fun z => PMF.pure (obs z)) v b)
  simp only [PMF.pure_map, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at native
  exact native

end
end OwfCommit.FallbackMean
