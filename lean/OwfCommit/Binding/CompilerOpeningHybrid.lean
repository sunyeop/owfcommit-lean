import OwfCommit.Commitment.MainTheorem
import OwfCommit.Commitment.PublicStopBinding
import OwfCommit.Arguments.Soundness.EdgeDephasing
import OwfCommit.Opening.DecodedShares
import OwfCommit.Simulation.RewindCircuit
import OwfCommit.Arguments.Permutations.PermutationDecoder

/-! Realize the compiler's initial share test as a measurement of the
verified opening state. All probabilities retain the original mass. -/
namespace OwfCommit.CompilerTarget.OpeningHybrid

open Matrix ClassicalInteraction
open scoped Classical ComplexOrder MatrixOrder ENNReal
noncomputable section

def born {d : ℕ} (E ρ : Operator d) : ℝ := (E * ρ).trace.re

abbrev probability (q : PMF Bool) : ℝ := (q true).toReal

private theorem sqrt_measure {d : ℕ} {E : Operator d} (hE : E.PosSemidef) :
    (CFC.sqrt E)ᴴ * CFC.sqrt E = E := by
  have h : (CFC.sqrt E)ᴴ = CFC.sqrt E := (CFC.sqrt_nonneg E).posSemidef.1
  rw [h, ← sq, CFC.sq_sqrt E hE.nonneg]

/-- Read the acceptance effect with a two-outcome quantum instrument. -/
def instrument {d : ℕ} (E : Operator d) (hE : E.PosSemidef)
    (hEc : (1-E).PosSemidef) : Instrument Bool d where
  rank _ := 1
  kraus b _ := CFC.sqrt (if b then E else 1-E)
  complete := by
    rw [Fintype.sum_bool]
    simp only [Finset.univ_unique, Finset.sum_singleton, Bool.false_eq_true, ↓reduceIte]
    rw [sqrt_measure hEc, sqrt_measure hE, add_comm E, sub_add_cancel]

theorem born_instrument {d : ℕ} (E ρ : Operator d) (hE : E.PosSemidef)
    (hEc : (1-E).PosSemidef) (b : Bool) :
    born (if b then E else 1-E) ρ =
      (∑ j, ((instrument E hE hEc).kraus b j * ρ *
        ((instrument E hE hEc).kraus b j)ᴴ).trace).re := by
  change born (if b then E else 1-E) ρ =
    (∑ _ : Fin 1, (CFC.sqrt (if b then E else 1-E) * ρ *
      (CFC.sqrt (if b then E else 1-E))ᴴ).trace).re
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Matrix.trace_mul_cycle, sqrt_measure (by cases b <;> assumption)]
  rfl

private theorem born_nonneg {d : ℕ} {E ρ : Operator d}
    (hE : E.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ born E ρ := by
  rw [born, ← sqrt_measure hE, ← Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same _).trace_nonneg).1

private theorem born_le_trace {d : ℕ} {E ρ : Operator d}
    (hEc : (1-E).PosSemidef) (hρ : ρ.PosSemidef) : born E ρ ≤ ρ.trace.re := by
  simpa only [born, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg]
    using born_nonneg hEc hρ

/-- Missing state mass is sent to rejection. For a complemented
distinguisher, complement the effect after verification. -/
def bornLaw {d : ℕ} (E ρ : Operator d) (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (hρ : ρ.PosSemidef) (mass : ρ.trace.re ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then born E ρ else 1 - born E ρ)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (born_nonneg hE hρ)
      (sub_nonneg.mpr ((born_le_trace hEc hρ).trans mass)), add_comm (born E ρ),
      sub_add_cancel, ENNReal.ofReal_one])

@[simp] theorem probability_bornLaw {d : ℕ} (E ρ : Operator d) (hE : E.PosSemidef)
    (hEc : (1-E).PosSemidef) (hρ : ρ.PosSemidef) (mass : ρ.trace.re ≤ 1) :
    probability (bornLaw E ρ hE hEc hρ mass) = born E ρ := by
  rw [probability, bornLaw, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (born_nonneg hE hρ)

variable (t : OpeningTest) (P : BitProtocol) (n : ℕ)

private theorem verified_eq :
    t.challengeState P n false =
      EdgeDephasing.selection (fun i => P.verify n (t.transcript i) (t.bit i) (t.witness i))
        t.state := by
  ext i j : 1
  simp [OpeningTest.challengeState, EdgeDephasing.selection]

theorem verified_pos : (t.challengeState P n false).PosSemidef := by
  rw [verified_eq]
  exact EdgeDephasing.selection_pos _ t.state_pos

theorem verified_trace : (t.challengeState P n false).trace.re ≤ 1 := by
  rw [verified_eq]
  exact (EdgeDephasing.selection_trace_le _ t.state_pos).trans t.trace_le_one

/-- Apply each of the phase flips strictly before the selected index. -/
def phaseBefore {d : ℕ} :
    List (Fin d → Bool) → ℕ → Operator d → Operator d
  | b :: bs, i+1, ρ => phaseBefore bs i (XorHybrid.phaseFlip b ρ)
  | _, _, ρ => ρ

private theorem phase_trace {d : ℕ} (bs : List (Fin d → Bool)) (i : ℕ) (ρ : Operator d) :
    (phaseBefore bs i ρ).trace = ρ.trace := by
  induction bs generalizing i ρ with
  | nil => rfl
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [phaseBefore, ih]
      simp [Matrix.trace, Matrix.diag, XorHybrid.phaseFlip]

private theorem phase_pos {d : ℕ} (bs : List (Fin d → Bool)) (i : ℕ) (ρ : Operator d)
    (hρ : ρ.PosSemidef) : (phaseBefore bs i ρ).PosSemidef := by
  induction bs generalizing i ρ with
  | nil => exact hρ
  | cons b bs ih =>
    cases i with
    | zero => exact hρ
    | succ i =>
      rw [phaseBefore]
      apply ih
      rw [XorHybrid.phaseFlip_eq_conjugation]
      exact hρ.mul_mul_conjTranspose_same _

/-- The two challenge states for one selected share. -/
def selectedState {d : ℕ} (bs : List (Fin d → Bool)) (i : Fin bs.length)
    (ρ : Operator d) (measured : Bool) : Operator d :=
  if measured then XorHybrid.dephase (bs.get i) (phaseBefore bs i.val ρ)
  else phaseBefore bs i.val ρ

theorem selected_pos {d : ℕ} (bs : List (Fin d → Bool)) (i : Fin bs.length) (ρ : Operator d)
    (hρ : ρ.PosSemidef) (b : Bool) : (selectedState bs i ρ b).PosSemidef := by
  cases b
  · exact phase_pos bs i.val ρ hρ
  · exact EdgeDephasing.dephase_pos _ (phase_pos bs i.val ρ hρ)

theorem selected_trace {d : ℕ} (bs : List (Fin d → Bool)) (i : Fin bs.length)
    (ρ : Operator d) (b : Bool) : (selectedState bs i ρ b).trace = ρ.trace := by
  cases b
  · exact phase_trace bs i.val ρ
  · simpa only [selectedState, ↓reduceIte, EdgeDephasing.dephase_trace] using phase_trace bs i.val ρ

private theorem list_differences {d : ℕ} (bs : List (Fin d → Bool)) (ρ : Operator d) :
    List.ofFn (fun i : Fin bs.length => selectedState bs i ρ false - selectedState bs i ρ true) =
      XorHybrid.shareDifferences bs ρ := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons b bs ih =>
    rw [List.ofFn_succ, XorHybrid.shareDifferences, ← ih]
    rfl

/-- The final acceptance effect with the requested gap orientation. -/
def effect (negate : Bool) : Operator t.dim :=
  if negate then 1-t.effect else t.effect

private theorem effect_pos (negate : Bool) : (effect t negate).PosSemidef := by
  cases negate
  · exact t.effect_pos
  · exact t.effect_le_one

private theorem effect_comp_pos (negate : Bool) : (1-effect t negate).PosSemidef := by
  cases negate
  · exact t.effect_le_one
  · simpa [effect] using t.effect_pos

/-- Apply the previous share phase flips to the actual verified state.
Only the selected share is dephased in the measured challenge. -/
def share (bs : List (Fin t.dim → Bool)) (negate : Bool) (i : Fin bs.length) (b : Bool) : PMF Bool :=
  let ρ := t.challengeState P n false
  bornLaw (effect t negate) (selectedState bs i ρ b) (effect_pos t negate) (effect_comp_pos t negate)
    (selected_pos bs i ρ (verified_pos t P n) b) (by rw [selected_trace]; exact verified_trace t P n)

theorem probability_share (bs : List (Fin t.dim → Bool)) (negate : Bool) (i : Fin bs.length) (b : Bool) :
    probability (share t P n bs negate i b) =
      born (effect t negate) (selectedState bs i (t.challengeState P n false) b) := by
  simp only [share, probability_bornLaw]

/-- A bit dephasing is the equal mixture of the coherent state and its
phase flip. The maximum gap on this row is half its verified mass. -/
theorem share_gap_half (bs : List (Fin t.dim → Bool)) (negate : Bool) (i : Fin bs.length) :
    |probability (share t P n bs negate i false) - probability (share t P n bs negate i true)| ≤
      (t.challengeState P n false).trace.re / 2 := by
  let ρ := phaseBefore bs i.val (t.challengeState P n false)
  let b := bs.get i
  let E := effect t negate
  have pos : ρ.PosSemidef := phase_pos _ _ _ (verified_pos t P n)
  have flipped : (XorHybrid.phaseFlip b ρ).PosSemidef := by
    rw [XorHybrid.phaseFlip_eq_conjugation]
    exact pos.mul_mul_conjTranspose_same _
  have tr : (XorHybrid.phaseFlip b ρ).trace = ρ.trace := by
    simp [Matrix.trace,Matrix.diag,XorHybrid.phaseFlip]
  have double : XorHybrid.dephase b ρ + XorHybrid.dephase b ρ = ρ + XorHybrid.phaseFlip b ρ := by
    ext j k : 1
    by_cases h : b j = b k <;> simp [XorHybrid.dephase,XorHybrid.phaseFlip,h]
  have eq := congrArg (born E) double
  simp only [born,Matrix.mul_add,Matrix.trace_add,Complex.add_re] at eq
  change born E (XorHybrid.dephase b ρ) + born E (XorHybrid.dephase b ρ) =
    born E ρ + born E (XorHybrid.phaseFlip b ρ) at eq
  have low := born_nonneg (effect_pos t negate) flipped
  have high := born_le_trace (effect_comp_pos t negate) flipped
  have low' := born_nonneg (effect_pos t negate) pos
  have high' := born_le_trace (effect_comp_pos t negate) pos
  change 0 ≤ born E _ at low low'
  change born E _ ≤ _ at high high'
  rw [tr] at high
  rw [probability_share,probability_share]
  change |born E ρ - born E (XorHybrid.dephase b ρ)| ≤ _
  have total : ρ.trace = (t.challengeState P n false).trace := phase_trace _ _ _
  rw [← total]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem share_difference (bs : List (Fin t.dim → Bool)) (negate : Bool) (i : Fin bs.length) :
    probability (share t P n bs negate i false) - probability (share t P n bs negate i true) =
      orient negate (born t.effect (selectedState bs i (t.challengeState P n false) false -
        selectedState bs i (t.challengeState P n false) true)) := by
  cases negate
  · simp [share, effect, orient, born, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  · have traces :
        (selectedState bs i (t.challengeState P n false) false).trace =
        (selectedState bs i (t.challengeState P n false) true).trace := by rw [selected_trace, selected_trace]
    simp only [share, probability_bornLaw, effect, ↓reduceIte, orient, born, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.mul_sub, traces]
    ring

theorem share_sum (bs : List (Fin t.dim → Bool)) (negate : Bool) :
    (∑ i : Fin bs.length, (probability (share t P n bs negate i false) -
      probability (share t P n bs negate i true))) = orient negate (t.shareGapSum P n bs) := by
  have raw : (∑ i : Fin bs.length, born t.effect (selectedState bs i (t.challengeState P n false) false -
      selectedState bs i (t.challengeState P n false) true)) = t.shareGapSum P n bs := by
    rw [OpeningTest.shareGapSum, ← list_differences, List.map_ofFn, List.sum_ofFn]
    rfl
  simp_rw [share_difference]
  cases negate
  · exact raw
  · simp only [orient, ↓reduceIte, Finset.sum_neg_distrib, raw]

/-- Extra indices reject in both challenges and have zero signed gap. -/
def paddedShare (bs : List (Fin t.dim → Bool)) (negate : Bool) {G : ℕ}
    (i : Fin G) (b : Bool) : PMF Bool :=
  if h : i.val < bs.length then share t P n bs negate ⟨i.val,h⟩ b else PMF.pure false

theorem padded_sum (bs : List (Fin t.dim → Bool)) (negate : Bool) {G : ℕ} (fit : bs.length ≤ G) :
    (∑ i : Fin G, (probability (paddedShare t P n bs negate i false) -
      probability (paddedShare t P n bs negate i true))) = orient negate (t.shareGapSum P n bs) := by
  let inc : Fin bs.length ↪ Fin G :=
    ⟨Fin.castLE fit, fun _ _ h => Fin.ext (congrArg (fun j : Fin G => j.val) h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map inc)), Finset.sum_map]
  · simpa only [paddedShare, show ∀ i, (inc i).val = i.val from fun _ => rfl,
      Fin.isLt, ↓reduceDIte, Fin.eta] using share_sum t P n bs negate
  · intro j _ outside
    have hj : ¬ j.val < bs.length := by
      intro h
      exact outside (Finset.mem_map.mpr ⟨⟨j.val,h⟩,Finset.mem_univ _, Fin.ext rfl⟩)
    rw [paddedShare, dite_eq_right hj, paddedShare, dite_eq_right hj, sub_self]

def initial {G : ℕ} [NeZero G] (bs : List (Fin t.dim → Bool)) (negate : Bool) (b : Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Fin G)).bind fun i => paddedShare t P n bs negate i b

/-- Select the component from the fixed fair-bit tape of the padded sampler. -/
def initialTape (bs : List (Fin t.dim → Bool)) (negate b : Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Bits (Nat.clog 2 bs.length))).bind fun tape =>
    paddedShare t P n bs negate (PermutationDecoder.binary _ tape) b

theorem initialTape_eq (bs : List (Fin t.dim → Bool)) (negate b : Bool) :
    initialTape t P n bs negate b =
      initial (G := PermutationSampling.padded bs.length) t P n bs negate b := by
  unfold initialTape initial
  let read := PermutationDecoder.binary (Nat.clog 2 bs.length)
  change (PMF.uniformOfFintype (Bits (Nat.clog 2 bs.length))).bind
    ((fun i => paddedShare t P n bs negate i b) ∘ read) = _
  rw [← PMF.bind_map, PermutationDecoder.map_uniform]
  rfl

private theorem probability_initial {G : ℕ} [NeZero G] (bs : List (Fin t.dim → Bool)) (negate b : Bool) :
    probability (initial (G := G) t P n bs negate b) =
      (∑ i : Fin G, probability (paddedShare t P n bs negate i b)) / (G : ℝ) := by
  rw [initial, probability, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fin, ← Finset.mul_sum, div_eq_inv_mul, probability]
  · intro i _
    exact ENNReal.mul_ne_top ((PMF.uniformOfFintype (Fin G)).apply_ne_top i)
      ((paddedShare t P n bs negate i b).apply_ne_top true)

/-- The initial compiler law is exactly the oriented attacker gap divided
by the number of padded share indices. -/
theorem initial_gap {G : ℕ} [NeZero G] (bs : List (Fin t.dim → Bool)) (fit : bs.length ≤ G)
    (validParity : ∀ i, P.verify n (t.transcript i) (t.bit i) (t.witness i) = true →
      t.bit i = XorHybrid.parityLabel bs i) (negate : Bool) :
    probability (initial (G := G) t P n bs negate false) -
      probability (initial (G := G) t P n bs negate true) = orient negate (t.signedGap P n) / G := by
  rw [probability_initial, probability_initial, ← sub_div, ← Finset.sum_sub_distrib,
    padded_sum t P n bs negate fit, ← t.signedGap_eq_shareGapSum P n bs validParity]

/-- The actual padded opening decoder supplies parity on each valid branch
of the public-abort attack. -/
theorem stopped_initial_gap {G : ℕ} [NeZero G] (R : PublicStop.Rule)
    (U : HonestOpeningRealization P) (fit : (U.shareLabels (R.restrictedTest n t) n).length ≤ G)
    (negate : Bool) :
    let r := R.restrictedTest n t
    let bs := U.shareLabels r n
    probability (initial (G := G) r P n bs negate false) -
      probability (initial (G := G) r P n bs negate true) =
        orient negate (t.signedGap (R.protocol P) n) / G := by
  dsimp only
  rw [← R.restricted_gap P n t]
  exact initial_gap _ P n _ fit (U.parity_of_valid _ n) negate

theorem stopped_initialTape_gap (R : PublicStop.Rule) (U : HonestOpeningRealization P) (negate : Bool) :
    let r := R.restrictedTest n t
    let bs := U.shareLabels r n
    probability (initialTape r P n bs negate false) -
      probability (initialTape r P n bs negate true) =
        orient negate (t.signedGap (R.protocol P) n) / PermutationSampling.padded bs.length := by
  dsimp only
  rw [initialTape_eq, initialTape_eq]
  exact stopped_initial_gap t P n R U (Nat.le_pow_clog (by decide) _) negate

end
end OwfCommit.CompilerTarget.OpeningHybrid
