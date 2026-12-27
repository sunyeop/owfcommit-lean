import OwfCommit.Opening.DecodedShares
import OwfCommit.Extraction.SourceExtraction
import OwfCommit.Commitment.ExponentialHiding
import OwfCommit.Binding.CompilerBound
import OwfCommit.Commitment.OverlapInduction
import OwfCommit.Binding.BindingBound
import OwfCommit.Commitment.GapAsymptotics
import OwfCommit.Commitment.HidingBound
import OwfCommit.Recording.MixedRecording
import Mathlib.Tactic.FieldSimp

/-!
# Security of the bit commitment from quantitative bounds

`MainClaim` states the implication in Theorem 1.1 for fixed computation and execution
models. The argument here takes construction data and quantitative bounds as hypotheses.
It uses the hiding estimates uniformly over receivers and chooses one sign and one
inverse-polynomial threshold for the binding reduction.
-/

namespace OwfCommit

open Filter
open scoped ENNReal

/-- The first stage may keep a quantum state correlated with its measured
    classical target. Only then is the independent key sampled (Definition 3.6). -/
structure TargetHashGame where
  width : ℕ → ℕ
  Key : ℕ → Type
  keygen : (n : ℕ) → PMF (Key n)
  hash : (n : ℕ) → Key n → Bits (width n) → Message
  Attack : Type
  Memory : Attack → ℕ → Type
  first : (B : Attack) → (n : ℕ) → PMF (Bits (width n) × Memory B n)
  second : (B : Attack) → (n : ℕ) → Key n → Bits (width n) → Memory B n →
    PMF (Option (Bits (width n)))

/-- Sample the target and the attacker's memory jointly, then draw the independent key.
Success requires a different input with the same hash under that key. -/
noncomputable def TargetHashGame.experiment (H : TargetHashGame) (B : H.Attack) (n : ℕ) :
    PMF Bool :=
  (H.first B n).bind fun (target, memory) =>
    (H.keygen n).bind fun key =>
      (H.second B n key target memory).map fun
        | none => false
        | some x => decide (x ≠ target ∧ H.hash n key x = H.hash n key target)

/-- An inverse-polynomial threshold defined at all lengths, including zero. -/
noncomputable def inversePower (n k : ℕ) : ℝ := ((↑(n + 1) : ℝ)⁻¹) ^ k

private theorem inversePower_pos (n k : ℕ) : 0 < inversePower n k := by
  unfold inversePower
  positivity

private theorem ofReal_inversePower (n k : ℕ) :
    ENNReal.ofReal (inversePower n k) = (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k := by
  rw [inversePower, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [ENNReal.ofReal_natCast]

/-- Choose the sign of a distinguishing gap according to whether the test is complemented. -/
def orient (complement : Bool) (gap : ℝ) : ℝ := if complement then -gap else gap

/-- Quantitative inputs to the last reduction. For fixed attack, sign and
    exponent, the hash adversary and the schedules are fixed across lengths.
    The bounds aggregate the subnormalized ensembles of copies in Section 8. -/
structure BindingAlgorithms {d : ℕ → ℕ} (M : ComputationModel d) (f : FunctionFamily d)
    (gap : ℕ → ℝ) (H : TargetHashGame) where
  adversary : H.Attack
  grid : ℕ → ℕ
  copies : ℕ → ℕ
  trials : ℕ → ℕ
  miss : ℕ → ℝ
  loss : ℕ → ℝ
  tail : ℕ → ℝ
  pairSuccess : ℕ → ℝ
  pairThreshold : ℕ → ℝ
  grid_pos : ∀ n, 0 < grid n
  copies_pos : ∀ n, 0 < copies n
  trials_pos : ∀ n, 0 < trials n
  polynomial : ∃ l : ℕ, ∀ᶠ n in atTop, grid n ^ 2 * copies n * trials n ≤ (n + 1) ^ l
  /-- Signed hybrids, reflected histories and the two per-branch accounting
      estimates for the sampled share and stopped copy in Section 8. -/
  compiler : ∀ᶠ n in atTop,
    Nonempty (CompilerBoundsAt (grid n) (copies n) (trials n) (gap n)
      ((H.experiment adversary n) true).toReal (miss n) (loss n) (tail n))
  /-- CHV, fingerprint and heavy-input bounds for one uniformly sampled pair.
      The inverter and inverse-polynomial floor are fixed across lengths. -/
  extractPair : ∃ (I : M.UniformQPT) (j : ℕ), ∀ᶠ n in atTop,
    Nonempty (SourceExtractionAt (f n) (M.run I n) (pairSuccess n) (pairThreshold n)
      (inversePower n j))

/-- Add the recording bounds for the same algorithms and schedules. -/
structure BindingEstimates {d : ℕ → ℕ} (M : ComputationModel d) (f : FunctionFamily d)
    (gap : ℕ → ℝ) (H : TargetHashGame) (k : ℕ) extends BindingAlgorithms M f gap H where
  /-- Recorded paths, conditional IH and source sampling laws, state repair,
      and polynomial schedules from Sections 5–8. The leaf-miss, root candidate
      count and first-occurrence estimates are derived from these data. -/
  recording : ∃ C : ℕ, ∀ᶠ n in atTop,
    let d₀ := inversePower n k / (grid n : ℝ)
    let tol := C * (d₀ / (copies n : ℝ))^2 / (n + 1 : ℕ)
    Nonempty (RecordingCertificate (trials n) (copies n) tol (miss n) (loss n)
                (pairSuccess n) (pairThreshold n)) ∧ tail n ≤ d₀ / 8

/-- A polynomial multiple of negligible collision probability eventually
    lies below the square of the chosen inverse-polynomial gap. -/
private theorem scaled_collision {n k l g s w : ℕ} {adv : ℝ}
    (hn : 1 ≤ n) (hg : 0 < g) (hs : 0 < s) (hw : 0 < w)
    (hpoly : g^2 * s * w ≤ (n+1)^l) (ha : adv ≤ inversePower n (k+k+l+1)) :
    (s : ℝ) * w * adv ≤ (inversePower n k / g)^2 / 2 := by
  let x : ℝ := ↑(n+1)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 2 ≤ n+1)
  have hx' : 0 < x := by linarith
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hb : (g : ℝ)^2 * s * w / x^l ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    dsimp [x]
    exact_mod_cast hpoly
  have hfactor : ((g : ℝ)^2 * s * w / x^l) * (1 / x) ≤ 1 / 2 := by
    simpa only [one_mul] using mul_le_mul hb (one_div_le_one_div_of_le (by norm_num) hx)
      (by positivity : 0 ≤ 1 / x) zero_le_one
  calc
    _ ≤ (s : ℝ) * w * inversePower n (k+k+l+1) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = (inversePower n k / g)^2 * (((g : ℝ)^2 * s * w / x^l) * (1 / x)) := by
      change (s : ℝ) * w * (x⁻¹)^(k+k+l+1) = ((x⁻¹)^k / g)^2 * _
      rw [inv_pow, inv_pow, pow_add, pow_add, pow_add, pow_one]
      field_simp
    _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hfactor (sq_nonneg (inversePower n k / g))

private theorem BindingEstimates.collision_frequently {d M f gap H k}
    (B : BindingEstimates (d := d) M f gap H k) (hf : IsPostQuantumOWF M f)
    (large : ∃ᶠ n in atTop, inversePower n k ≤ gap n) :
    ¬ Negligible (fun n => (H.experiment B.adversary n) true) := by
  intro secure
  obtain ⟨l, hpoly⟩ := B.polynomial
  obtain ⟨C, hrec⟩ := B.recording
  obtain ⟨I, j, hi⟩ := B.extractPair
  have rare : ∀ᶠ n in atTop, B.pairSuccess n < B.pairThreshold n := by
    filter_upwards [hi, (negligible_iff_eventually_lt_inv_pow.mp (hf.oneWay I)) j] with n he hn
    obtain ⟨w⟩ := he
    apply lt_of_not_ge
    intro bad
    apply hn.not_ge
    rw [← ofReal_inversePower]
    exact (ENNReal.ofReal_le_ofReal (w.lower (f := f) (run := M.run I) bad)).trans
      ENNReal.ofReal_toReal_le
  have low := (negligible_iff_eventually_lt_inv_pow.mp secure) (k+k+l+1)
  obtain ⟨n, hn, he⟩ := (large.and_eventually <|
    B.compiler.and (hrec.and (hpoly.and (rare.and (low.and (eventually_ge_atTop (32*C+1))))))).exists
  obtain ⟨⟨compiler⟩, ⟨⟨record⟩, ht⟩, hb, hp, ha, hnC⟩ := he
  let d₀ := inversePower n k / (B.grid n : ℝ)
  have hg : 0 < (B.grid n : ℝ) := by exact_mod_cast B.grid_pos n
  have hs : 1 ≤ (B.copies n : ℝ) := by exact_mod_cast B.copies_pos n
  have hd : 0 < d₀ := div_pos (inversePower_pos n k) hg
  have h1 : d₀ ≤ 1 := by
    apply (div_le_one hg).mpr
    have hn1 : (1 : ℝ) ≤ (↑(n+1) : ℝ) := by exact_mod_cast (Nat.le_add_left 1 n)
    exact (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn1)).trans
      (by exact_mod_cast B.grid_pos n : (1 : ℝ) ≤ B.grid n)
  have htol := scaled_recording_error (d := d₀) hs (Nat.cast_nonneg C)
    (by positivity : (0 : ℝ) < ↑(n+1)) (by exact_mod_cast (by omega : 32*C ≤ n+1))
  obtain ⟨hm, hl⟩ := record.totals (B.trials_pos n) (by linarith) (by positivity) hp
  have ha' : ((H.experiment B.adversary n) true).toReal ≤ inversePower n (k+k+l+1) := by
    rw [← ofReal_inversePower] at ha
    exact (ENNReal.toReal_le_toReal ((H.experiment B.adversary n).apply_ne_top _)
      ENNReal.ofReal_ne_top).mpr ha.le |>.trans_eq (ENNReal.toReal_ofReal (inversePower_pos _ _).le)
  have hc := scaled_collision (by omega : 1 ≤ n) (B.grid_pos n) (B.copies_pos n)
    (B.trials_pos n) hb ha'
  exact (not_lt_of_ge ((div_le_div_of_nonneg_right hn hg.le).trans compiler.bound))
    (compiler_below_gap hd h1 hc (hm.trans htol) (hl.trans htol) ht)

/-- The root error of Theorem 5.5 with δ = 1/14. -/
noncomputable def treeHidingError (width : ℕ) : ℝ≥0∞ :=
  expEnvelope (((1 : ℝ) / 14) ^ 2 / 32) width +
    expEnvelope (3 * Real.log 2 / 2) width

/-- The mask error from the compression gap, expressed as an exponential. -/
noncomputable def maskHidingError (compression : ℕ) : ℝ≥0∞ :=
  expEnvelope (Real.log 2 / 2) compression

/-- An analytic choice from the public grid. It may depend on the function.
    The protocol itself runs all threshold choices. -/
structure TreeThresholds {n d : ℕ} (f : Bits n → Bits d) (depth : ℕ) where
  bucket : ℕ
  positive : 1 ≤ bucket
  inRange : bucket ≤ n
  thresholds : List (Fin 7)
  length_eq : thresholds.length = depth
  overlap : ∀ k ≤ depth, let v := (Overlap.sourceLevel f bucket).follow (thresholds.take k)
    (∀ x, v.first x = true ∨ v.second x = true) ∧ min (2^k / (n : ℝ)) (1/14) ≤ v.overlap

theorem treeThresholds_exist {n d : ℕ} (hn : 0 < n) (f : Bits n → Bits d) (depth : ℕ) :
    Nonempty (TreeThresholds f depth) := by
  obtain ⟨t, ht, htn, js, hl, hjs⟩ := Overlap.exists_source_grid hn f depth
  exact ⟨⟨t, ht, htn, js, hl, hjs⟩⟩

/-- The protocol, its public parameters, and the per-attack binding estimates. -/
structure ProtocolData {d : ℕ → ℕ} (M : ComputationModel d) (E : ExecutionModel)
    (f : FunctionFamily d) (P : BitProtocol) (H : TargetHashGame) where
  efficient : E.uniformClassicalP P
  honestOpening : HonestOpeningRealization P
  treeDepth : ℕ → ℕ
  repeats : ℕ → ℕ
  repeatBound : ∃ k : ℕ, ∀ᶠ n in atTop, repeats n ≤ (n + 1) ^ k
  /-- These schedules and the adversary must be realized uniformly by the algorithms
      in Sections 6–8. The sign is a single bit for the whole family. -/
  reductions : ∀ (A : E.Attack) (sign : Bool) (k : ℕ),
    Nonempty (BindingEstimates M f
      (fun n => let t := E.openingTest P A n
                orient sign (t.shareGapSum P n (honestOpening.shareLabels t n))) H k)

/-- An abstract hash game also needs an estimate for its compression gap. -/
structure ProtocolReductionData {d : ℕ → ℕ} (M : ComputationModel d) (E : ExecutionModel)
    (f : FunctionFamily d) (P : BitProtocol) (H : TargetHashGame)
    extends ProtocolData M E f P H where
  compression : ℕ → ℕ
  wide : ∀ᶠ n in atTop, n ≤ compression n ∧ compression n ≤ H.width n

/-- A hash backend supplies a uniform reduction to inversion of the OWF. -/
structure ConstructionData {d : ℕ → ℕ} (M : ComputationModel d) (E : ExecutionModel)
    (f : FunctionFamily d) (P : BitProtocol) (H : TargetHashGame)
    extends ProtocolReductionData M E f P H where
  hashReduction : ∀ (B : H.Attack) (k : ℕ),
    (∃ᶠ (n : ℕ) in atTop, (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k ≤ (H.experiment B n) true) →
    ∃ (I : M.UniformQPT) (j : ℕ), ∃ᶠ n in atTop,
      (↑(n + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ j ≤ inversionProbability f (M.run I) n

/-- Interpreting receiver views with an abstract backend also requires a
    bound on the views that backend returns. -/
structure ConstructionBounds {d : ℕ → ℕ} (M : ComputationModel d) (E : ExecutionModel)
    (f : FunctionFamily d) (P : BitProtocol) (H : TargetHashGame)
    extends ConstructionData M E f P H where
  receiverBound : ∀ᶠ n in atTop, TreeThresholds (f n) (treeDepth n) →
    ∀ R : E.Receiver n, (E.views P n R).traceDistance ≤
    (repeats n : ℝ≥0∞) * (4 * treeHidingError (H.width n) + maskHidingError (compression n))

/-- For every one-way family in the fixed model, there exists an efficient, perfectly
correct, statistically hiding and collapse-binding bit commitment. -/
def MainClaim {d : ℕ → ℕ} (M : ComputationModel d) (E : ExecutionModel) : Prop :=
  ∀ f : FunctionFamily d, IsPostQuantumOWF M f → ∃ P : BitProtocol,
    E.uniformClassicalP P ∧ PerfectlyCorrect P ∧ StatisticallyHiding E P ∧ CollapseBinding E P

/-- For the specified construction, bound hiding by the worst receiver distance. A
non-negligible opening gap would yield an inverter successful on infinitely many
lengths. -/
theorem ConstructionBounds.security {d : ℕ → ℕ} {M : ComputationModel d} {E : ExecutionModel}
    {f : FunctionFamily d} {P : BitProtocol} {H : TargetHashGame}
    (C : ConstructionBounds M E f P H) (hf : IsPostQuantumOWF M f) :
    E.uniformClassicalP P ∧ PerfectlyCorrect P ∧ StatisticallyHiding E P ∧ CollapseBinding E P := by
  refine ⟨C.efficient, C.honestOpening.perfectlyCorrect, ?_, ?_⟩
  · let worst (n : ℕ) := ⨆ R : E.Receiver n, (E.views P n R).traceDistance
    obtain ⟨k, hk⟩ := C.repeatBound
    have hN : ∀ᶠ n in atTop, n ≤ H.width n := C.wide.mono fun _ h => h.1.trans h.2
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have htree : Negligible (fun n => treeHidingError (H.width n)) :=
      negligible_of_eventually_le_exp_sum (by norm_num) (by positivity) hN hN
        (Eventually.of_forall fun _ => le_rfl)
    have hmask : Negligible (fun n => maskHidingError (C.compression n)) :=
      negligible_of_eventually_le_exp (by positivity) (C.wide.mono fun _ h => h.1)
        (Eventually.of_forall fun _ => le_rfl)
    refine ⟨worst, hiding_negligible_of_repetition htree hmask hk ?_,
      fun n R => le_iSup (fun R : E.Receiver n => (E.views P n R).traceDistance) R⟩
    filter_upwards [C.receiverBound, eventually_ge_atTop (1 : ℕ)] with n hview hn
    obtain ⟨grid⟩ := treeThresholds_exist hn (f n) (C.treeDepth n)
    exact iSup_le (hview grid)
  · intro A
    by_contra hbad
    let g (n : ℕ) := (E.openingTest P A n).signedGap P n
    obtain ⟨k, hfreq⟩ := not_negligible_iff_frequently_inv_pow_le.mp hbad
    have heither : ∃ᶠ n in atTop, inversePower n k ≤ g n ∨ inversePower n k ≤ -(g n) := by
      apply hfreq.mono
      intro n hn
      rw [← ofReal_inversePower] at hn
      exact le_abs.mp ((ENNReal.ofReal_le_ofReal_iff (abs_nonneg (g n))).mp hn)
    have fixedSign : ∃ sign : Bool, ∃ᶠ n in atTop, inversePower n k ≤ orient sign (g n) := by
      rcases frequently_or_distrib.mp heither with pos | neg
      · exact ⟨false, pos⟩
      · exact ⟨true, neg⟩
    obtain ⟨sign, hsign⟩ := fixedSign
    obtain ⟨B⟩ := C.reductions A sign k
    have hshare : ∃ᶠ n in atTop, inversePower n k ≤
        orient sign ((E.openingTest P A n).shareGapSum P n
          (C.honestOpening.shareLabels (E.openingTest P A n) n)) := by
      apply hsign.mono
      intro n hn
      rw [← C.honestOpening.signedGap_eq_decodedShareGapSum]
      exact hn
    obtain ⟨l, hcollision⟩ := not_negligible_iff_frequently_inv_pow_le.mp
      (B.collision_frequently hf hshare)
    obtain ⟨I, j, hinv⟩ := C.hashReduction B.adversary l hcollision
    exact (hf.oneWay I).not_frequently_inv_pow_le j hinv

/-- It suffices to provide the protocol, target hash game and construction bounds for every
efficiently computable family of polynomial output width. -/
theorem mainClaim_of_construction {d : ℕ → ℕ} {M : ComputationModel d} {E : ExecutionModel}
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ C k : ℕ, ∀ n, d n ≤ C * (n + 1) ^ k) →
      ∃ (P : BitProtocol) (H : TargetHashGame), Nonempty (ConstructionBounds M E f P H)) :
    MainClaim M E := by
  intro f hf
  obtain ⟨P, H, ⟨C⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨P, C.security hf⟩

end OwfCommit
