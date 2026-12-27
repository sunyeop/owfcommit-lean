import OwfCommit.Extraction.CHV.IdealBound

/-! The all-honest tail of the common CHV game. With no prefix, the
joint measurement is independent of the uniform score target. An
accepting pair has a successful target at its first label. -/
namespace OwfCommit.ExtractionBoundTail

open ClassicalInteraction Matrix ProverInstruments
open CHVJointOutput CHVRelationGame PublicHashKey OperationalPooledCHV
open CHVCommonGame CHVSetupBound CHVDiscreteCut
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local irreducible] ProtocolGrid.schedule

private theorem first_label {q : ℕ} {W : Type} (rel : Bits q → W → Bool)
    (r : PairReport (Bits q) W) (hr : wins rel r = true) :
    ∃ y, (extract y r).any (rel y) = true := by
  rcases r with _ | ⟨⟨y,w⟩,⟨z,v⟩⟩
  · contradiction
  simp only [wins, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨y, by simp [extract,hr.1.1,hr.1.2]⟩

private theorem mass_nonneg {d : ℕ} {E ρ : Operator d}
    (hE : E.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (E * ρ).trace.re := by
  have he : (CFC.sqrt E)ᴴ * CFC.sqrt E = E := by
    have h : (CFC.sqrt E)ᴴ = CFC.sqrt E := (CFC.sqrt_nonneg E).posSemidef.1
    rw [h, ← sq, CFC.sq_sqrt E hE.nonneg]
  rw [← he, ← Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same _).trace_nonneg).1

/-- A single target-independent measurement, with no restriction on
its internal labels or on the number of paths encoding a given pair. -/
theorem terminal_average {d q : ℕ} {R W : Type} (M : Measurement R d)
    (ρ : Operator d) (hρ : ρ.PosSemidef)
    (encodePair : R → PairReport (Bits q) W) (rel : Bits q → W → Bool) :
    (1 / (2 : ℝ)^q) * (M.coarse (fun r => wins rel (encodePair r)) * ρ).trace.re ≤
      ∑ y : Bits q, ((PMF.uniformOfFintype (Bits q)) y).toReal *
        (M.coarse (fun r => (extract y (encodePair r)).any (rel y)) * ρ).trace.re := by
  simp only [Measurement.coarse, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum, Finset.mul_sum, HeavyTransfer.uniform_bit_mass]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro o _
  have h := mass_nonneg (M.positive o) hρ
  have hpos (y : Bits q) :
      0 ≤ (1 / (2 : ℝ)^q) * ((if (extract y (encodePair (M.report o))).any (rel y)
        then M.effect o else 0) * ρ).trace.re := by
    split
    · exact mul_nonneg (by positivity) h
    · simp
  split
  next good =>
    obtain ⟨y, hy⟩ := first_label rel _ good
    exact le_trans (le_of_eq (by rw [ite_eq_left hy]))
      (Finset.single_le_sum (s := Finset.univ) (fun z _ => hpos z) (Finset.mem_univ y))
  next =>
    simpa only [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero] using
      Finset.sum_nonneg (s := Finset.univ) (fun z _ => hpos z)

/-- The binary ceiling in the public stopping rule loses at most a factor
of two, even if it consumes every row. -/
theorem tail_size (m n a B : ℕ) (hb : 0 < B) :
    (2 : ℝ)^(tail m n a B) * (inversePower n a / 2) ≤ 2 * B := by
  let t := 2 * B * (n+1)^a
  have bound : (2 : ℕ)^(tail m n a B) ≤ 2*t :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (min_le_right _ _)).trans
      (NativeSourceInversion.fingerprintRange_le (target := t) (by unfold t; positivity))
  have h : (2 : ℝ)^(tail m n a B) ≤ 2*(t : ℝ) := by exact_mod_cast bound
  have pos : 0 < inversePower n a / 2 := half_pos (PublicModelAsymptotic.inverse_pos n a)
  rw [← le_div_iff₀ pos, mul_div_assoc, CHVDiscreteCut.scale]
  exact h

/-- If the honest tail consumes all rows, the independent-label
bound already suffices for the quadratic threshold. -/
theorem all_tail_scale {k m n a B : ℕ} {δ p : ℝ} (hb : 0 < B)
    (hk : 0 < k) (hcut : (depth m n a B).val = 0)
    (hδ : δ ≤ 1 / (2 * (B : ℝ))) (hp : inversePower n a / 2 ≤ p) :
    let ε := inversePower n a / 2
    δ * (ε^2 / ((2 : ℝ)^k * ((k + m : ℕ) : ℝ)^2)) ≤ (1 / (2 : ℝ)^(k+m)) * p := by
  intro ε
  have he : 0 < ε := half_pos (PublicModelAsymptotic.inverse_pos n a)
  have hq : 1 ≤ ((k + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + m by omega)
  have hq2 : (1 : ℝ) ≤ ((k + m : ℕ) : ℝ)^2 := one_le_pow₀ hq
  have eq : tail m n a B = m := by
    have h : m - tail m n a B = 0 := hcut
    exact le_antisymm (min_le_left _ _) (Nat.sub_eq_zero_iff_le.mp h)
  have htail : (2 : ℝ)^m * ε ≤ 2 * B := by
    simpa only [eq] using tail_size m n a B hb
  have hde : δ * ((2 : ℝ)^m * ε) ≤ 1 := by
    calc
      _ ≤ (1 / (2 * (B : ℝ))) * ((2 : ℝ)^m * ε) := mul_le_mul_of_nonneg_right hδ (by positivity)
      _ ≤ (1 / (2 * (B : ℝ))) * (2 * B) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 1 := by field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / (2 : ℝ)^(k+m)))
  change _ ≤ 1 / (2 : ℝ)^(k+m) * ε
  rw [pow_add]
  have hqpos : 0 < ((k + m : ℕ) : ℝ) := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (hde.trans hq2) he.le]

open private OwfCommit.CHVCommonGame.honestScore
  OwfCommit.CHVCommonGame.extractionScore from OwfCommit.Extraction.CHV.CommonGame

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "q₀" => TreeSourceExtraction.labelWidth n (D n)
local notation "P₀" => OperationalPooledCHV.program X c j context

/-- The actual common game at zero prefix depth, including the original
state, abort outcomes and context distribution. -/
theorem zero_prefix (θ : ℝ) (pos : 0 < θ) (small : θ ≤ 1/2) :
    (1 / (2 : ℝ)^q₀) * honestProbability X c j 0 context ≤
      extractionProbability X c j 0 context θ pos small := by
  unfold honestProbability extractionProbability
  rw [Finset.sum_eq_single (0 : Fin ((0 : Fin (TreeSourceExtraction.pivots n (D n)+1)).val+1))]
  case h₀ =>
    intro s _ hs
    apply False.elim
    apply hs
    apply Fin.ext
    have h := s.isLt
    simp only [Fin.val_zero] at h ⊢
    omega
  case h₁ => simp
  simp only [Fin.val_zero, Nat.zero_add, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Nat.cast_one, inv_one, ENNReal.toReal_one, one_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have h := terminal_average (terminalOutput X c j 0 context i [])
    (selectedState X c j 0).density (selectedState X c j 0).positive
    (encode (P₀).index) (relation P₀)
  simp only [wins_encode, PMF.uniformOfFintype_apply] at h
  exact h

/-- Quantitative lower bound for every admissible sender and precision at
which all rows are in the honest tail. -/
theorem zero_depth (cfg : Parameters) (δ : ℝ) (a : ℕ)
    (hk : 0 < ThresholdParameters.output n 0)
    (hδ : δ ≤ 1 / (2 * (cfg.cutoff : ℝ)))
    (hcut : (depth (TreeSourceExtraction.pivots n (D n)) n a cfg.cutoff).val = 0)
    (hp : inversePower n a / 2 ≤ honestProbability X c j
      (depth (TreeSourceExtraction.pivots n (D n)) n a cfg.cutoff) context) :
    let ε := inversePower n a / 2
    δ * (ε^2 / ((2 : ℝ)^(ThresholdParameters.output n 0) * (q₀ : ℝ)^2)) ≤
      extractionProbability X c j
        (depth (TreeSourceExtraction.pivots n (D n)) n a cfg.cutoff) context
        cfg.coin cfg.positive_real cfg.half_real := by
  have hb : 0 < cfg.cutoff := lt_of_lt_of_le (by decide) cfg.cutoff_ge
  refine (all_tail_scale hb hk hcut hδ hp).trans ?_
  rw [show depth (TreeSourceExtraction.pivots n (D n)) n a cfg.cutoff = 0 from Fin.ext hcut]
  exact zero_prefix X c j context cfg.coin cfg.positive_real cfg.half_real

/-- The external estimate is now needed only where a strictly positive
prefix remains. This part may have its own constant. -/
def PositivePrefixBound (cfg : Parameters) (δ : ℝ) : Prop :=
  ∀ {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k b : ℕ}
    (X : Native I f n h sign k b) (a : ℕ) c j,
    let ε := inversePower n a / 2
    let q := TreeSourceExtraction.labelWidth n (D n)
    let cut := depth (TreeSourceExtraction.pivots n (D n)) n a cfg.cutoff
    0 < cut.val →
    ε < honestProbability X c j cut (PMF.pure (0 : Fin 1)) →
    δ * (ε^2 / ((2 : ℝ)^(ThresholdParameters.output n 0) * (q : ℝ)^2)) ≤
      extractionProbability X c j cut (PMF.pure (0 : Fin 1)) cfg.coin cfg.positive_real cfg.half_real

/-- The minimum of the two constants works uniformly at every length. -/
theorem lowerBound {cfg : Parameters} {δ : ℝ}
    (positive : PositivePrefixBound (I := I) (f := f) cfg δ) :
    CHVIdealBound.LowerBound (I := I) (f := f) cfg (min δ (1 / (2 * (cfg.cutoff : ℝ)))) := by
  intro n h sign k b X a c j ε q cut hk _ hp
  rcases Nat.eq_zero_or_pos (depth (TreeSourceExtraction.pivots n (D n)) n a cfg.cutoff).val with hz | hz
  · exact zero_depth X c j _ cfg _ a hk.1 (min_le_right _ _) hz hp.le
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      (positive X a c j hz hp)

/-- No restriction on the cutoff or coin beyond the original parameter type. -/
theorem ideal_of_positive_prefix
    (bound : ∃ (cfg : Parameters) (δ : ℝ), 0 < δ ∧ PositivePrefixBound (I := I) (f := f) cfg δ) :
    ∃ (cfg : Parameters) (δ : ℝ), 0 < δ ∧ CHVIdealBound.LowerBound (I := I) (f := f) cfg δ := by
  obtain ⟨cfg,δ,hδ,h⟩ := bound
  have hb : 0 < cfg.cutoff := lt_of_lt_of_le (by decide) cfg.cutoff_ge
  exact ⟨cfg,_,lt_min hδ (by positivity),lowerBound h⟩

end
end OwfCommit.ExtractionBoundTail
