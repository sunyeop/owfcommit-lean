import OwfCommit.Binding.SecondPhase.SecondParentCount
import OwfCommit.Binding.SecondPhase.ParentBudget
import OwfCommit.Extraction.SecondPhaseRawCut

/-! Average the conditional second root bound over its physical prefix
law. The state space can be arbitrary. -/
namespace OwfCommit.SecondRootBudget

open CausalIH NativeHonestTree NativeTape.Reader NativeSenderOpening PrivateStopping
open scoped Classical ENNReal

open private OwfCommit.SubtreeTupleLaw.expect_mono_support from OwfCommit.Trees.SubtreeTupleLaw
open private OwfCommit.ParentBudget.affine_expect from OwfCommit.Binding.SecondPhase.ParentBudget

noncomputable section

private theorem scaled_sqrt_mean {X : Type} (μ : PMF X) (count : X → ℕ) (B : ℕ)
    (positive : 0 < B) (scale coeff : ℝ) (scale_pos : 0 < scale) (coeff_nonneg : 0 ≤ coeff)
    (moment : expect μ (fun x => (count x : ℝ≥0∞)) ≤ (B : ℝ≥0∞)) :
    expect μ (fun x => ENNReal.ofReal (coeff * Real.sqrt (scale * (count x : ℝ)))) ≤
      ENNReal.ofReal (coeff * Real.sqrt (scale * (B : ℝ))) := by
  let atMean := Real.sqrt (scale * (B : ℝ))
  let intercept := coeff * atMean / 2
  let slope := coeff * scale / (2 * atMean)
  have atMean_pos : 0 < atMean := Real.sqrt_pos.mpr (by positivity)
  have square : atMean^2 = scale * (B : ℝ) := Real.sq_sqrt (by positivity)
  have intercept_nonneg : 0 ≤ intercept := by dsimp [intercept]; positivity
  have slope_nonneg : 0 ≤ slope := by dsimp [slope]; positivity
  have tangent (x : ℝ) (nonneg : 0 ≤ x) : coeff * Real.sqrt (scale*x) ≤ intercept+slope*x := by
    have radicand : 0 ≤ scale*x := by positivity
    have line : Real.sqrt (scale*x) ≤ (scale*x + atMean^2)/(2*atMean) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [sq_nonneg (Real.sqrt (scale*x) - atMean),Real.sq_sqrt radicand]
    refine (mul_le_mul_of_nonneg_left line coeff_nonneg).trans_eq ?_
    dsimp only [slope,intercept]
    field_simp [atMean_pos.ne']
    ring
  have at_cap : intercept + slope*(B : ℝ) = coeff*atMean := by
    calc
      _ = coeff*(atMean^2 + scale*(B : ℝ))/(2*atMean) := by
        dsimp only [slope,intercept]
        field_simp [atMean_pos.ne']
      _ = _ := by
        rw [← square]
        field_simp [atMean_pos.ne']
        ring
  calc
    _ ≤ expect μ (fun x => ENNReal.ofReal intercept + ENNReal.ofReal slope * (count x : ℝ≥0∞)) := by
      apply expect_mono
      intro x
      have point := ENNReal.ofReal_le_ofReal (tangent (count x) (Nat.cast_nonneg _))
      rwa [ENNReal.ofReal_add intercept_nonneg (by positivity), ENNReal.ofReal_mul slope_nonneg,
        ENNReal.ofReal_natCast] at point
    _ = ENNReal.ofReal intercept + ENNReal.ofReal slope * expect μ (fun x => (count x : ℝ≥0∞)) :=
      OwfCommit.ParentBudget.affine_expect μ _ _ _
    _ ≤ ENNReal.ofReal intercept + ENNReal.ofReal slope * (B : ℝ≥0∞) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left moment zero_le)
    _ = _ := by
      rw [← ENNReal.ofReal_natCast B, ← ENNReal.ofReal_mul slope_nonneg,
        ← ENNReal.ofReal_add intercept_nonneg (by positivity), at_cap]

/-- Average event probabilities on the original PMF, using only the
conditional bound on its support and the mean of the integer statistic. -/
theorem average_two {H X : Type} (μ : PMF H) (finish : H → PMF X) (event : X → Bool)
    (count : H → ℕ) (B : ℕ) (positive : 0 < B)
    (scale coeff : ℝ) (scale_pos : 0 < scale) (coeff_nonneg : 0 ≤ coeff)
    (moment : expect μ (fun h => (count h : ℝ≥0∞)) ≤ (B : ℝ≥0∞))
    (conditional : ∀ h ∈ μ.support, ((finish h).map event) true ≤
      ENNReal.ofReal (coeff * Real.sqrt (scale * (count h : ℝ)))) :
    (((μ.bind finish).map event) true) ≤ min 1 (ENNReal.ofReal (coeff * Real.sqrt (scale * (B : ℝ)))) := by
  apply le_min (PMF.coe_le_one _ _)
  rw [PMF.map_bind,PMF.bind_apply]
  change expect μ (fun h => ((finish h).map event) true) ≤ _
  exact (OwfCommit.SubtreeTupleLaw.expect_mono_support μ conditional).trans
    (scaled_sqrt_mean μ count B positive scale coeff scale_pos coeff_nonneg moment)

/-- Combine the fixed-child mean with the exact integer second root hash
length, and then apply the manuscript's real-exponent ceiling. -/
theorem manuscript_of_count {H X : Type} (μ : PMF H) (finish : H → PMF X) (event : X → Bool)
    (count : H → ℕ) (m k v q : ℕ) (c : ℝ) (nonneg : 0 ≤ c) (nonempty : v < m)
    (moment : expect μ (fun h => (count h : ℝ≥0∞)) ≤ (32 : ℝ≥0∞)^(v+1) * 2^((m-v-1)*k))
    (conditional : ∀ h ∈ μ.support, ((finish h).map event) true ≤
      min 1 (ENNReal.ofReal (c * (q : ℝ)^4 * Real.sqrt
        ((2 : ℝ)^m * ((count h : ℝ) / 2^((m-v)*k + m*k/42)))))) :
    ((μ.bind finish).map event) true ≤ ENNReal.ofReal (SecondPhaseRawCut.manuscriptRate m k c q) := by
  let w := m-v-1
  let a := (m-v)*k + m*k/42
  let scale := (2 : ℝ)^m / 2^a
  let B : ℕ := 32^(v+1) * 2^(w*k)
  have kept : m-w = v+1 := by dsimp [w]; omega
  have hash_width : a = (w+1)*k + m*k/42 := by
    have equal : m-v = w+1 := by dsimp [w]; omega
    dsimp only [a]
    rw [← equal]
  have moments : expect μ (fun h => (count h : ℝ≥0∞)) ≤ (B : ℝ≥0∞) := by
    simpa [B,w] using moment
  have local_bound (h) (live : h ∈ μ.support) : ((finish h).map event) true ≤
      ENNReal.ofReal (c * (q : ℝ)^4 * Real.sqrt (scale * (count h : ℝ))) := by
    have bound := (conditional h live).trans (min_le_right _ _)
    simpa only [scale,a, ← mul_div_assoc, mul_div_right_comm] using bound
  have average := average_two μ finish event count B (by positivity) scale (c * (q : ℝ)^4)
    (by positivity) (by positivity) moments local_bound
  have formula : scale * (B : ℝ) = (2 : ℝ)^m * ((32 : ℝ)^(m-w) * 2^(w*k) / 2^a) := by
    rw [kept]
    simp only [scale,B,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [formula,← ENNReal.ofReal_one,← ENNReal.ofReal_min] at average
  change _ ≤ ENNReal.ofReal (SecondPhaseRawCut.rate m k w a c q) at average
  rw [hash_width] at average
  exact average.trans (ENNReal.ofReal_le_ofReal ((SecondPhaseRawCut.rate_le_rootRate m k w nonneg q).trans
    (SecondPhaseRawCut.rootRate_le_manuscriptRate m k nonneg q)))

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n)) {C : Circuit} (D : Recording C)

private abbrev A := ProtocolGrid.schedule K f
private abbrev fit := (ProtocolGrid.normal_iff K f n).mp normal
private abbrev grid := ProtocolGrid.thresholdAt K f n (fit K f n normal) ((A K f).copies.pair n i).1

abbrev arity {F : NativeTargetHash.Family} (n : ℕ) := ProtocolGrid.rootPred F n+1

abbrev threshold := (grid K f n normal i).2.2

abbrev root := ThresholdParameters.rootSpec n (arity (F := F) n) (threshold K f n normal i) (Nat.zero_lt_succ _) true

abbrev child (a : Fin (arity (F := F) n)) := Shape.regular
  (ThresholdParameters.widths (d n) (grid K f n normal i) (fit K f n normal)) (ThresholdParameters.depth n)
  (1+a.val*subtreeSize (ThresholdParameters.depth n))

/-- All second jobs through the children, stopping just before the root. -/
abbrev prior := (List.ofFn (fun a => secondOrder (child K f n normal i a))).flatten

abbrev width (_ : Fin (arity (F := F) n)) := ThresholdParameters.k n

abbrev rootClock := SecondJobGuard.start K f n i (prior K f n normal i)

private theorem hash_width : (root K f n normal i).hashWidth =
    (arity (F := F) n-(threshold K f n normal i).val) * ThresholdParameters.k n +
      arity (F := F) n * ThresholdParameters.k n / 42 := by
  change ThresholdParameters.rootHash (arity (F := F) n) (ThresholdParameters.k n) (threshold K f n normal i).val true = _
  simp only [ThresholdParameters.rootHash, ↓reduceIte,Nat.add_mul,Nat.mul_assoc]
  omega

variable (keep : Finset (Fin (arity (F := F) n))) (childLists : Row D → Fin (arity (F := F) n) → Finset Message)

/-- The second root reads the fixed child sets on the live row. An earlier
abort is retained as an empty output of the root experiment. -/
def rootWords : Option (Row D) → PMF (Finset Message)
  | none => PMF.pure ∅
  | some p => SecondParentCount.jobWords K f n i D (prior K f n normal i) (root K f n normal i)
      (width (F := F) n) keep (childLists p) p

def tupleCount (o : Option (Row D)) : ℕ :=
  o.elim 0 fun p => (SecondTupleCount.fixedTuples (width (F := F) n) keep (childLists p)).card

/-- Average the actual guarded second root job over the original input
posterior law. The sole counting input is the bound from the fixed kept
children on that same prefix law. -/
theorem native_job_bound (μ : PMF (Option (Row D)))
    (nonempty : (threshold K f n normal i).val < arity (F := F) n)
    (atRoot : ∀ p, some p ∈ μ.support →
      (p.transcript[SecondJobGuard.branchIndex K f n i]?).map Prod.snd = some [true] ∧
        p.transcript.length = rootClock K f n normal i)
    (moment : expect μ (fun o => (tupleCount n D keep childLists o : ℝ≥0∞)) ≤
      (32 : ℝ≥0∞)^((threshold K f n normal i).val+1) *
        2^((arity (F := F) n-(threshold K f n normal i).val-1)*ThresholdParameters.k n)) :
    (((μ.bind (rootWords K f n normal i D keep childLists)).map (fun S => decide (2 ≤ S.card))) true) ≤
      ENNReal.ofReal (SecondPhaseRawCut.manuscriptRate (arity (F := F) n) (ThresholdParameters.k n) 52
        ((root K f n normal i).outputWidth+(root K f n normal i).challenges)) := by
  apply manuscript_of_count μ (rootWords K f n normal i D keep childLists) _ (tupleCount n D keep childLists)
    (arity (F := F) n) (ThresholdParameters.k n) (threshold K f n normal i).val _ 52 (by norm_num) nonempty moment
  intro o live
  rcases o with _ | p
  · simp [rootWords,PMF.pure_map]
  · obtain ⟨chosen,atClock⟩ := atRoot p live
    have partition : secondOrder (SourceCompletion.shape K f n normal i) =
        prior K f n normal i ++ (0,root K f n normal i) :: [] := rfl
    have bound := (SecondParentCount.job_bounds K f n normal i D (prior K f n normal i) []
      0 (root K f n normal i) (width (F := F) n) keep (childLists p) partition p chosen atClock).2
    rw [SecondParentCount.tupleDensity,hash_width K f n normal i] at bound
    exact bound

end Native

end
end OwfCommit.SecondRootBudget
