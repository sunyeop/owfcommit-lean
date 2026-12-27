import OwfCommit.Extraction.TreeSourceExtraction

/-! Change from a uniform target to the OWF challenge directly on the
distribution of the returned preimage. The scoring predicate is never
used by the inverter. -/
namespace OwfCommit.CHVMeasuredTransfer

open NativeSourceInversion
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.NativeSourceInversion.sum_probability from OwfCommit.Extraction.NativeSourceInversion

variable {n d range : ℕ} {Λ : ℝ} (P : TargetSchedule d Λ) (F : Fingerprints d range)
  (f : Bits n → Bits d)

abbrev key (v : P.Context) (y : Bits d) := P.label v.1 v.2.1 y = v.2.2
abbrev bucket (v : P.Context) := F.bucket (P.heavy f v.1) (key P v)
abbrev positive (v : P.Context) (x : Bits n) (g : Fin F.experiment.seeds) :=
  F.positive (P.heavy f v.1) (key P v) (f x) g

/-- Summing the equal-probability seed atoms gives the measured
marginal, with the original probability of abort unchanged. -/
theorem seed_product {A G : Type} [Fintype A] [Fintype G] (μ : PMF (Option (A × G)))
    (x : A) (g : G) (equal : ∀ h, μ (some (x,h)) = μ (some (x,g))) :
    (μ (some (x,g))).toReal = (1 / (Fintype.card G : ℝ)) * ((μ.map (Option.map Prod.fst)) (some x)).toReal := by
  have total : (μ.map (Option.map Prod.fst)) (some x) = ∑ h : G, μ (some (x,h)) := by
    rw [PMF.map_apply,tsum_fintype,Fintype.sum_option,Fintype.sum_prod_type]
    simp only [Option.map_none,Option.some_ne_none,ite_false,zero_add,Option.map_some,Option.some.injEq]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ ne
      simp [Ne.symm ne]
    · simp
  rw [total, ENNReal.toReal_sum (fun h _ => PMF.apply_ne_top _ _)]
  simp only [equal,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have pos : 0 < (Fintype.card G : ℝ) := by
    let _ : Nonempty G := ⟨g⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  field_simp

/-- A distribution on decoded (preimage, current fingerprint seed),
and the distribution obtained by discarding that seed. -/
structure Output where
  joint : P.Context → PMF (Option (Bits n × Fin F.experiment.seeds))
  fresh : ∀ v x g, (joint v (some (x,g))).toReal = F.experiment.seedMass g * (((joint v).map (Option.map Prod.fst)) (some x)).toReal
  verified : ∀ v x, 0 < (((joint v).map (Option.map Prod.fst)) (some x)).toReal → key P v (f x)

variable {P F f} (D : Output P F f)
abbrev Output.read (v : P.Context) : PMF (Option (Bits n)) := (D.joint v).map (Option.map Prod.fst)

/-- The finite-sum score is the Born probability of accepting the
decoded pair. An abort is explicitly scored as false. -/
def test (v : P.Context) : Option (Bits n × Fin F.experiment.seeds) → Bool
  | none => false
  | some (x,g) => decide (positive P F f v x g)

def transfer : HeavyTransfer f Λ where
  contexts := P.contexts
  contextLaw := P.contextLaw
  seedWidth := P.seedWidth
  t := P.t
  delta₁ := P.delta₁
  delta₃ := P.delta₃
  budget := P.budget
  label := P.label
  extract i s a := D.read ⟨i,s,a⟩

def scored (v : P.Context) : ℝ :=
  ∑ x, ∑ g, if positive P F f v x g then (D.joint v (some (x,g))).toReal else 0

theorem scored_probability (v : P.Context) :
    scored D v = (((D.joint v).map (test (F := F) (f := f) v)) true).toReal := by
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [scored,test,Bool.true_eq_false,ite_false,ENNReal.toReal_zero,zero_add]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : positive P F f v x g <;> simp [h]
  · intro o _
    split
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

private def matched (v : P.Context) :=
  ∑ y, if P.heavy f v.1 y ∧ key P v y then (transfer D).returnedFiber v.1 v.2.1 v.2.2 y else 0

private theorem matched_eq (v : P.Context) :
    matched D v = ∑ x, if P.heavy f v.1 (f x) ∧ key P v (f x) then (D.read v (some x)).toReal else 0 := by
  unfold matched HeavyTransfer.returnedFiber
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp [transfer]
  · intro y _ ne
    simp [Ne.symm ne]
  · simp

private theorem mass_le_one (v : P.Context) : (∑ x, (D.read v (some x)).toReal) ≤ 1 := by
  have sum := OwfCommit.NativeSourceInversion.sum_probability (D.read v)
  rw [Fintype.sum_option] at sum
  linarith only [sum, (ENNReal.toReal_nonneg : 0 ≤ (D.read v none).toReal)]

/-- For each target, fresh fingerprinting bounds the contribution of
light returned values by the size of that target's heavy bucket. -/
theorem scored_le (v : P.Context) :
    scored D v ≤ matched D v + (bucket P F f v).card / (range : ℝ) := by
  let cost : ℝ := (bucket P F f v).card / (range : ℝ)
  have cost_nonneg : 0 ≤ cost := by dsimp [cost]; positivity
  have each (x : Bits n) :
      (∑ g, if positive P F f v x g then (D.joint v (some (x,g))).toReal else 0) ≤
        (if P.heavy f v.1 (f x) ∧ key P v (f x) then (D.read v (some x)).toReal else 0) +
          (D.read v (some x)).toReal * cost := by
    have eqn : (∑ g, if positive P F f v x g then (D.joint v (some (x,g))).toReal else 0) =
        F.experiment.positive (bucket P F f v) (F.value (f x)) * (D.read v (some x)).toReal := by
      unfold FingerprintExperiment.positive
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : positive P F f v x g
      · rw [ite_eq_left h]
        have hh : F.experiment.hash g (F.value (f x)) ∈ (bucket P F f v).image (F.experiment.hash g) := h
        rw [ite_eq_left hh]
        exact D.fresh v x g
      · rw [ite_eq_right h]
        have hh : F.experiment.hash g (F.value (f x)) ∉ (bucket P F f v).image (F.experiment.hash g) := h
        rw [ite_eq_right hh,zero_mul]
    rw [eqn]
    by_cases h : P.heavy f v.1 (f x) ∧ key P v (f x)
    · have test_le : F.experiment.positive (bucket P F f v) (F.value (f x)) ≤ 1 := by
        rw [← F.experiment.normalized]
        exact Finset.sum_le_sum fun g _ => by split <;> simp [F.experiment.nonneg]
      rw [ite_eq_left h]
      exact (mul_le_of_le_one_left ENNReal.toReal_nonneg test_le).trans
        (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg cost_nonneg))
    · have outside : F.value (f x) ∉ bucket P F f v := by
        simpa only [bucket,F.mem_bucket,Equiv.symm_apply_apply] using h
      rw [ite_eq_right h,zero_add,mul_comm (D.read v (some x)).toReal]
      exact mul_le_mul_of_nonneg_right (F.experiment.positive_le _ outside) ENNReal.toReal_nonneg
  rw [scored,matched_eq]
  refine (Finset.sum_le_sum fun x _ => each x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  exact add_le_add_right (mul_le_of_le_one_left cost_nonneg (mass_le_one D v)) _

/-- The earlier counting lemma depends only on the schedule, heavy set
and hash. Its readout can therefore be taken empty. -/
private theorem mean_bucket : (∑ v, P.weight v * (bucket P F f v).card) ≤ Λ := by
  let T : SourceTerminalFamily := ⟨0,Fin.elim0,by simp⟩
  let empty : DecodedFamily (Bits n × Fin F.experiment.seeds) := ⟨T,fun j => nomatch (show Fin 0 from j)⟩
  let S : Family f Λ range := {
    schedule := P, fingerprints := F
    readout := fun _ => {
      measured := empty
      good := fun j => nomatch (show Fin 0 from j)
      heavyClass := fun j => nomatch (show Fin 0 from j)
      verified := fun j => nomatch (show Fin 0 from j)
      fresh := by simp [empty,T,DecodedFamily.mass] } }
  exact S.mean_bucket

def uniformScore : ℝ := ∑ v, P.weight v * scored D v

/-- Apply the fingerprint bound and the change of challenge distribution
to the measured output law. The inverter uses exactly the same preimages
as the checked experiment, discarding their fingerprint seeds. -/
theorem inversion (pos : 0 < Λ) :
    uniformScore D / Λ - 1 / (range : ℝ) ≤ (transfer D).challengeSuccess := by
  have honest : (∑ v, P.weight v * matched D v) = (transfer D).uniformHeavyMass := by
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type,TargetSchedule.weight,matched,transfer,
      HeavyTransfer.uniformHeavyMass,HeavyTransfer.publicAverage,HeavyTransfer.uniformGiven,Finset.mul_sum,mul_assoc]
    rfl
  have total : uniformScore D ≤ (transfer D).uniformHeavyMass + Λ / (range : ℝ) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun v _ =>
      mul_le_mul_of_nonneg_left (scored_le D v) (P.weight_nonneg v)).trans ?_
    simp_rw [mul_add,← mul_div_assoc]
    rw [Finset.sum_add_distrib,honest,← Finset.sum_div]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mean_bucket (P := P) (F := F) (f := f)) (Nat.cast_nonneg _)) _
  have bound := (div_le_div_of_nonneg_right (show uniformScore D - Λ / (range : ℝ) ≤
    (transfer D).uniformHeavyMass by linarith only [total]) pos.le).trans
      ((transfer D).change_of_measure pos)
  rw [sub_div,div_div,mul_comm (range : ℝ),← div_div,div_self pos.ne'] at bound
  exact bound

end
end OwfCommit.CHVMeasuredTransfer
