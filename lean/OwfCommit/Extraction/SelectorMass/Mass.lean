import OwfCommit.OneWayness.InverterBornCode

/-! Quantitative comparison of the padded selector and its live part.
The live fraction is bounded below uniformly over both selector sizes.
A joint distribution of challenge and candidate suffices for comparison.
The selector and the original preimage need not be retained as output. -/
namespace OwfCommit.SelectorMass

open Filter PublicHashKey PooledInverterSynthesis PooledInverterInstrument
open InverterValidExecution InverterBornCode InverterTapeTheorem
open NativeSenderOpening NativeCHVCompiler
open scoped ENNReal Classical
noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 800000
attribute [local irreducible] ProtocolGrid.schedule InverterTapeTheorem.family
open private OwfCommit.PermutationSampling.padded_le_twice from OwfCommit.Arguments.Permutations.PermutationSampling
open private OwfCommit.InverterValidExecution.valid_sum from OwfCommit.OneWayness.InverterValidExecution
open private OwfCommit.HeavyTransfer.bind_toReal from OwfCommit.Extraction.HeavyTransfer

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

theorem tape_card_le (n : ℕ) :
    Fintype.card (Tape I f n) ≤ 4 * Fintype.card (ValidTape I f n) := by
  let j := (ProtocolGrid.schedule I.wire f).componentsPred n + 1
  let r := (ProtocolGrid.schedule I.wire f).repetitionsPred n + 1
  rw [← Fintype.card_congr (validEquiv I f n)]
  change Fintype.card (Fin (Nat.clog 2 j + Nat.clog 2 r) → Bool) ≤
    4 * Fintype.card (Fin j × Fin r)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_add,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  calc
    _ ≤ (2*j) * (2*r) := Nat.mul_le_mul
      (OwfCommit.PermutationSampling.padded_le_twice (N := j) (Nat.succ_pos _))
      (OwfCommit.PermutationSampling.padded_le_twice (N := r) (Nat.succ_pos _))
    _ = _ := by ring

/-- Conditioning both selectors on live positions loses at most two bits. -/
theorem validMass_ge_quarter (n : ℕ) : (1:ℝ)/4 ≤ validMass I f n := by
  have hd : 0 < (Fintype.card (Tape I f n) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [validMass,div_le_div_iff₀ (by norm_num) hd,one_mul,mul_comm]
  exact_mod_cast tape_card_le I f n

def paddedAverage (n : ℕ) (err : Bits (d n) → Tape I f n → ℝ) : ℝ :=
  ∑ x : Bits n, ((PMF.uniformOfFintype (Bits n)) x).toReal *
    ∑ t : Tape I f n, ((PMF.uniformOfFintype (Tape I f n)) t).toReal * err (f n x) t

theorem validAverage_le_padded (n : ℕ) (err : Bits (d n) → Tape I f n → ℝ)
    (hn : ∀ (x : Bits n) t, 0 ≤ err (f n x) t) :
    validAverage I f n err ≤ 4 * paddedAverage I f n err := by
  have nonneg : 0 ≤ validAverage I f n err :=
    Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun t _ => mul_nonneg ENNReal.toReal_nonneg (hn x t.val))
  have scaled : validMass I f n * validAverage I f n err ≤ paddedAverage I f n err := by
    rw [validAverage,paddedAverage,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_left_comm,OwfCommit.InverterValidExecution.valid_sum]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply Finset.sum_le_sum
    intro t _
    split
    · exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg (hn x t)
  linarith only [scaled,mul_le_mul_of_nonneg_right (validMass_ge_quarter I f n) nonneg]

/-- Mix over all tapes, mask padding to abort, and keep only the original
challenge together with the measured candidate. -/
def joint (n : ℕ) (run : TapeLaw I f n) : PMF (Bits (d n) × Option (Bits n)) :=
  (PMF.uniformOfFintype (Bits n)).bind fun x =>
    (PMF.uniformOfFintype (Tape I f n)).bind fun t =>
      if (decode I f n t).isSome then (run (f n x) t).map (fun o => (f n x,o))
      else PMF.pure (f n x,none)

def jointCheck (n : ℕ) (z : Bits (d n) × Option (Bits n)) : Bool :=
  accepts (f n) z.1 z.2

theorem joint_score (n : ℕ) (run : TapeLaw I f n) :
    (((joint I f n run).map (jointCheck f n)) true).toReal =
      validMass I f n * validScore I f n run := by
  rw [joint,PMF.map_bind,OwfCommit.HeavyTransfer.bind_toReal,validScore,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [PMF.map_bind,OwfCommit.HeavyTransfer.bind_toReal,mul_left_comm,
    OwfCommit.InverterValidExecution.valid_sum I f n (fun t => success (f n) (f n x) (run (f n x) t))]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  split
  · rw [PMF.map_comp]
    rfl
  · rw [PMF.pure_map]
    simp [jointCheck,accepts,PMF.pure_apply]

def jointDistance (n : ℕ) (p q : TapeLaw I f n) : ℝ :=
  (registerView (joint I f n p) (joint I f n q)).traceDistance.toReal

/-- A comparison after forgetting the selector and averaging over the
preimage suffices. No pointwise comparison on copies is needed. -/
theorem score_difference_le (n : ℕ) (p q : TapeLaw I f n) :
    |validScore I f n p - validScore I f n q| ≤ 4 * jointDistance I f n p q := by
  have h := readout_traceBound (joint I f n p) (joint I f n q) (jointCheck f n)
  have finite : (registerView (joint I f n p) (joint I f n q)).traceDistance ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hs := ENNReal.toReal_mono finite h
  rw [ENNReal.toReal_ofReal (abs_nonneg _),joint_score,joint_score,← mul_sub,
    abs_mul,abs_of_nonneg (validMass_nonneg I f n)] at hs
  unfold jointDistance
  linarith only [hs,mul_le_mul_of_nonneg_right (validMass_ge_quarter I f n)
    (abs_nonneg (validScore I f n p - validScore I f n q))]

/-- Mean trace distance before conditioning on either selector. -/
def paddedCandidateError (n : ℕ) (p q : TapeLaw I f n) : ℝ :=
  paddedAverage I f n (fun y t => (registerView (p y t) (q y t)).traceDistance.toReal)

theorem candidateError_le (n : ℕ) (p q : TapeLaw I f n) :
    candidateError I f n p q ≤ 4 * paddedCandidateError I f n p q :=
  validAverage_le_padded I f n _ (fun _ _ => ENNReal.toReal_nonneg)

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n))
  (u : J.Program) (sign : Bool) (k a : ℕ)

local notation "nativeLaw" => nativeRun I f (InverterTapeTheorem.family J reflectionFor ideal u sign k a)
local notation "machineLaw" => fun code n y tape => (Augmented (width I f)).run code n (tapeInput n y tape)

/-- One extra unit of requested precision absorbs both selector paddings. -/
def averageCodeOfJointDistance
    (code : ℕ → (Augmented (width I f)).UniformQPT)
    (close : ∀ t, ∀ᶠ n in atTop,
      jointDistance I f n (nativeLaw n) (machineLaw (code t) n) ≤ inversePower n t) :
    AverageCode I f J reflectionFor ideal Augmented u sign k a where
  code t := code (t+1)
  score t := by
    filter_upwards [close (t+1),eventually_ge_atTop 3] with n h hn
    have poly : (4:ℝ) ≤ (↑(n+1) : ℝ)^1 := by rw [pow_one]; exact_mod_cast Nat.succ_le_succ hn
    have hs := PublicModelAsymptotic.scale_inverse (by norm_num : (0:ℝ) ≤ 4) poly h
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
      ((score_difference_le I f n (nativeLaw n) (machineLaw (code (t+1)) n)).trans hs))

/-- Alternatively, average per-tape errors over all selector words.
No pointwise error budget or uniform error over all copies is required. -/
def averageCodeOfPaddedCandidate
    (code : ℕ → (Augmented (width I f)).UniformQPT)
    (close : ∀ t, ∀ᶠ n in atTop,
      paddedCandidateError I f n (nativeLaw n) (machineLaw (code t) n) ≤ inversePower n t) :
    AverageCode I f J reflectionFor ideal Augmented u sign k a where
  code t := code (t+1)
  score t := by
    filter_upwards [close (t+1),eventually_ge_atTop 3] with n h hn
    have poly : (4:ℝ) ≤ (↑(n+1) : ℝ)^1 := by rw [pow_one]; exact_mod_cast Nat.succ_le_succ hn
    have hs := PublicModelAsymptotic.scale_inverse (by norm_num : (0:ℝ) ≤ 4) poly h
    exact (validScore_le_candidateError I f n (nativeLaw n) (machineLaw (code (t+1)) n)).trans
      (add_le_add le_rfl ((candidateError_le I f n _ _).trans hs))

end
end OwfCommit.SelectorMass
