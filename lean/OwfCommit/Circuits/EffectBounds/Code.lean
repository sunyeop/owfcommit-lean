import OwfCommit.Circuits.EffectBounds.Family

/-! An explicit per-row precision and a bridge from the approximate
program's measured score to the tape theorem. -/
namespace OwfCommit.EffectBound

open Filter NativeSenderOpening NativeCHVCompiler PublicHashKey CHVJointOracle
open InverterTapeTheorem InverterValidExecution PooledInverterSynthesis
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

theorem precision_polynomial (hd : HonestArgumentCost.Polynomial d) (t : ℕ) :
    HonestArgumentCost.Polynomial (fun n => precision (TreeSourceExtraction.pivots n (d n)) n t) := by
  obtain ⟨C,k,H⟩ := hd
  refine ⟨8*(7*(C+1)+1), (k+1)+t, ?_⟩
  intro n
  have h1 : n+1 ≤ (n+1)^(k+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n+1) (by omega : 1 ≤ k+1)
  have h2 : d n ≤ C*(n+1)^(k+1) :=
    (H n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have h3 : ThresholdParameters.inputWidth n (d n) ≤ (C+1)*(n+1)^(k+1) := by
    unfold ThresholdParameters.inputWidth
    rw [add_mul,one_mul]
    omega
  have h4 : TreeSourceExtraction.pivots n (d n)+1 ≤ (7*(C+1)+1)*(n+1)^(k+1) := by
    unfold TreeSourceExtraction.pivots
    rw [add_mul,one_mul,mul_assoc]
    omega
  unfold precision
  rw [pow_add,← mul_assoc, mul_assoc 8 (7 * (C + 1) + 1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h4)

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (u : J.Program) (sign : Bool) (k a : ℕ)
  (Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n))

theorem tape_precision {n : ℕ} (h : (ProtocolGrid.schedule I.wire f).normal n = true)
    (rows : FamilyRows J reflectionFor ideal u sign k a h) (t : ℕ)
    (hrows : familyNear J reflectionFor ideal u sign k a h rows
      (4 * (precision (TreeSourceExtraction.pivots n (d n)) n t : ℝ)⁻¹))
    (y : Bits (d n)) (tape : Tape I f n) :
    success (f n) y (nativeRun I f (InverterTapeTheorem.family J reflectionFor ideal u sign k a) n y tape) ≤
      success (f n) y (rowRun J reflectionFor ideal u sign k a h rows y tape) + inversePower n t / 2 := by
  refine (tape_success J reflectionFor ideal u sign k a h rows (by positivity) hrows y tape).trans ?_
  exact add_le_add le_rfl (total_loss (Nat.le_of_lt_succ (CHVDiscreteCut.depth
    (TreeSourceExtraction.pivots n (d n)) n a (CHVIdealBound.calibration ideal).cfg.cutoff).isLt) n t)

/-- Any remaining implementation error is charged only after the
finite-precision row substitution. A compiler need not reproduce the
ideal row maps exactly. -/
def averageCodeOfRows
    (code : ℕ → (Augmented (width I f)).UniformQPT)
    (rows : ∀ (_t n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true),
      FamilyRows J reflectionFor ideal u sign k a h)
    (close : ∀ t n h, familyNear J reflectionFor ideal u sign k a h (rows t n h)
      (4 * (precision (TreeSourceExtraction.pivots n (d n)) n t : ℝ)⁻¹))
    (backend : ∀ t, ∀ᶠ n in atTop, ∃ h : (ProtocolGrid.schedule I.wire f).normal n = true,
      validScore I f n (rowRun J reflectionFor ideal u sign k a h (rows t n h)) ≤
        validScore I f n (fun y tape => (Augmented (width I f)).run (code t) n (tapeInput n y tape)) +
          inversePower n t / 2) :
    AverageCode I f J reflectionFor ideal Augmented u sign k a where
  code := code
  score t := by
    filter_upwards [backend t] with n hn
    obtain ⟨h,hcode⟩ := hn
    refine (average_precision J reflectionFor ideal u sign k a h (rows t n h) t (close t n h)).trans ?_
    exact (add_le_add hcode le_rfl).trans_eq (by rw [add_assoc,add_halves])

end
end OwfCommit.EffectBound
