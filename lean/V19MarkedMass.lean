import V19MarkedSecond
import V19RecordedCopy

/-! Each completed first-hit execution can carry verified opening mass at only one copy. -/
namespace OwfCommit.V19MarkedMass
open NativeSenderOpening V19PrivateStopping V19PublicKey V19RecordedRun V19InstrumentReflection
open scoped Classical ENNReal
noncomputable section

def mean {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support) (s : X → ℝ) : ℝ :=
  ∑ j, ProverResponseLaw.prefixWeight μ e j * s (e j).val

theorem mean_map {X Y : Type} {k l : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support)
    (p : X → Y) {ν : PMF Y} (law : ν = μ.map p) (v : Fin l ≃ ν.support) (s : Y → ℝ) :
    mean ν v s = mean μ e (fun x => s (p x)) := by
  classical
  subst ν
  have atom (y : Y) : ((μ.map p) y).toReal =
      ∑ j, if y = p (e j).val then (μ (e j).val).toReal else 0 := by
    rw [← PMF.bind_pure_comp,ProverResponseLaw.Sectors.bind_support μ e,ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases h : y = p (e j).val <;> simp [Function.comp_apply,PMF.pure_apply,h]
    · exact fun j _ => ENNReal.mul_ne_top (μ.apply_ne_top _) (PMF.apply_ne_top _ _)
  simp only [mean,ProverResponseLaw.prefixWeight,atom,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let y : (μ.map p).support := ⟨p (e j).val, (PMF.mem_support_map_iff _ _ _).mpr ⟨_,(e j).property,rfl⟩⟩
  let b := v.symm y
  have hb : (v b).val = p (e j).val := congrArg Subtype.val (v.apply_symm_apply y)
  rw [Finset.sum_eq_single b]
  · simp [hb]
  · intro a _ ha
    have hn : (v a).val ≠ p (e j).val := fun eq => ha (v.injective (Subtype.ext (eq.trans hb.symm)))
    simp [hn]
  · simp

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
variable (D : Recording C) (choose : Predicate D (A I f) n) (active : Active (A I f) n)
  {W : ℕ} (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n)
variable {J : Type} [Fintype J] (copies : J ↪ Fin ((A I f).copies.count n))

def mass (i : Fin ((A I f).copies.count n)) (u : V19RecordedSecond.Draw I f C R n W) : ℝ :=
  (V19RecordedCollision.sector I f C R n i negate u).2 +
    (V19RecordedSecond.measurement I f C R n i L negate positive u).verified

private theorem point (u : V19MarkedDraw.Joint D (A I f) n) :
    (∑ j, mass I f C R n L negate positive (copies j)
      (V19MarkedDraw.read D (A I f) n R slots (copies j) u.1 u.2)) ≤ 1 := by
  classical
  let value := fun j => mass I f C R n L negate positive (copies j)
    (V19MarkedDraw.read D (A I f) n R slots (copies j) u.1 u.2)
  change ∑ j, value j ≤ 1
  have zero (j : J) (miss : ∀ h, u.2.firstHit = some h → h.copy ≠ copies j) : value j = 0 := by
    have none : V19RecordedFirstHit.atCopy D (A I f) n (copies j) u.2 = none := by
      cases h : u.2.firstHit with
      | none => simp [V19RecordedFirstHit.atCopy,h]
      | some mark => simp [V19RecordedFirstHit.atCopy,Option.filter,h,miss mark h]
    simp [value,mass,V19MarkedDraw.read,V19MarkedDraw.readSelected,V19FirstHitContinuation.project,none,
      V19RecordedCollision.sector,V19RecordedSecond.measurement,V19SenderUnlisted.measure,V19SenderUnlisted.skipped]
  by_cases found : ∃ (h : V19RecordedFirstHit.Hit D (A I f) n) (j : J), u.2.firstHit = some h ∧ h.copy = copies j
  · obtain ⟨h,j,hh,idx⟩ := found
    rw [Finset.sum_eq_single j]
    · exact V19RecordedCopy.mass_at I f C R n _ L negate positive _
    · intro a _ ha
      apply zero
      intro z hz same
      have eq := Option.some.inj (hh.symm.trans hz)
      exact ha (copies.injective ((eq ▸ same).symm.trans idx))
    · simp
  · rw [Finset.sum_eq_zero (fun j _ => zero j fun h hh same => found ⟨h,j,hh,same⟩)]
    norm_num

/-- The sum uses the original (unconditional) probability of each first hit. -/
theorem total :
    (∑ j, mean (V19MarkedDraw.fair D (A I f) n R choose active slots (copies j))
      (V19MarkedDraw.index D (A I f) n R choose active slots (copies j))
      (mass I f C R n L negate positive (copies j))) ≤ 1 := by
  classical
  let μ := V19MarkedDraw.full D (A I f) n R choose active
  let := (V19MarkedDraw.full_finite D (A I f) n R choose active).fintype
  let e := (Fintype.equivFin μ.support).symm
  simp_rw [mean_map μ e _ (V19MarkedDraw.fair_eq_map D (A I f) n R choose active slots _)]
  simp only [mean]
  rw [Finset.sum_comm,← ProverResponseLaw.prefixWeight_sum μ e]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.mul_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (point I f C R n D slots L negate positive copies (e j).val)
    (show 0 ≤ ProverResponseLaw.prefixWeight μ e j from ENNReal.toReal_nonneg)

end
end OwfCommit.V19MarkedMass
