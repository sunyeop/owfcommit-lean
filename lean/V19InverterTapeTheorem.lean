import V19CHVIdealBound
import V19PooledInverterSynthesis

/-! The calibrated manuscript reduction only needs one-sided preimage
success on live explicit tapes. The public fair tape and the original
uniform-input inversion experiment are averaged in Lean. -/
namespace OwfCommit.V19InverterTapeTheorem

open Filter NativeSenderOpening V19NativeCHVCompiler V19PublicKey
open V19PooledInverterSynthesis
open scoped Classical ENNReal
noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 1700

open private OwfCommit.HeavyTransfer.bind_toReal from HeavyTransfer

/-- The preimage test of the original OWF game at a fixed challenge. -/
def accepts {n m : ℕ} (f : Bits n → Bits m) (y : Bits m) : Option (Bits n) → Bool
  | none => false
  | some x => decide (f x = y)

def success {n m : ℕ} (f : Bits n → Bits m) (y : Bits m) (out : PMF (Option (Bits n))) : ℝ :=
  ((out.map (accepts f y)) true).toReal

private theorem success_abort {n m : ℕ} (f : Bits n → Bits m) (y : Bits m) :
    success f y (PMF.pure none) = 0 := by
  simp [success, accepts, PMF.pure_apply]

private theorem success_nonneg {n m : ℕ} (f : Bits n → Bits m) (y : Bits m)
    (out : PMF (Option (Bits n))) : 0 ≤ success f y out := ENNReal.toReal_nonneg

private theorem success_bind {A : Type} [Fintype A] {n m : ℕ}
    (f : Bits n → Bits m) (y : Bits m) (μ : PMF A) (out : A → PMF (Option (Bits n))) :
    success f y (μ.bind out) = ∑ a, (μ a).toReal * success f y (out a) := by
  simp only [success,PMF.map_bind,OwfCommit.HeavyTransfer.bind_toReal]

/-- The same probability-weighted sum propagates a one-sided error
through each independent draw. -/
private theorem average_le {A : Type} [Fintype A] (μ : PMF A) (p q : A → ℝ) (ε : ℝ)
    (h : ∀ a, p a ≤ q a + ε) :
    (∑ a, (μ a).toReal * p a) ≤ (∑ a, (μ a).toReal * q a) + ε := by
  have total : ∑ a, (μ a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => μ.apply_ne_top i),← tsum_fintype
      (L := SummationFilter.unconditional A),μ.tsum_coe,ENNReal.toReal_one]
  calc
    _ ≤ ∑ a, (μ a).toReal * (q a + ε) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,total,one_mul]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

private theorem inversion_eq (L : InverterLaw d) (n : ℕ) :
    (inversionProbability f L n).toReal =
      ∑ x, ((PMF.uniformOfFintype (Bits n)) x).toReal * success (f n) (f n x) (L n (f n x)) := by
  change (((PMF.uniformOfFintype (Bits n)).bind fun x =>
    (L n (f n x)).map (accepts (f n) (f n x))) true).toReal = _
  rw [OwfCommit.HeavyTransfer.bind_toReal]
  rfl

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)

local notation "cal" => V19CHVIdealBound.calibration ideal

private theorem paperBound (u : J.Program) (sign : Bool) (k a : ℕ) :
    V19PaperInterpreter.Estimate J u sign k a (cal).constant (reflectionFor u) (cal).cfg :=
  V19AdaptiveTheorem.nativeBound J (cal).constant (cal).cfg reflectionFor
    (fun p s k' a' => (V19CHVPhysicalTarget.estimate_iff J p s k' a' (cal).constant
      (reflectionFor p) (cal).cfg).mp ((cal).estimate J p s k' a' (reflectionFor p))) u sign k a

/-- The manuscript's actual endpoint family, with the same calibration
and reflection that define the target reduction. -/
def family (u : J.Program) (sign : Bool) (k a : ℕ) :
    V19NativeCHVCompiler.Family I f sign k a (fun _ => 2 * (cal).constant) :=
  V19PaperInterpreter.family J u sign k a (cal).constant (reflectionFor u) (cal).cfg
    (paperBound J reflectionFor ideal u sign k a)

/-- This is the selected native challenge instrument's readout. -/
def readAt (u : J.Program) (sign : Bool) (k a : ℕ) :
    ∀ n, V19HeavyPooledInversion.Local I f n :=
  (V19PooledInverterInstrument.native (family J reflectionFor ideal u sign k a)).readAt

theorem readAt_pooled (u : J.Program) (sign : Bool) (k a : ℕ) :
    V19HeavyPooledInversion.pooled I f (readAt J reflectionFor ideal u sign k a) =
      (family J reflectionFor ideal u sign k a).pooled := by
  unfold readAt
  rw [← V19PooledInverterInstrument.Instruments.pooled_law,V19PooledInverterInstrument.native_law]

variable {M : ComputationModel d}
  {Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n)}

/-- At each fixed precision one uniform explicit-tape code suffices. The
comparison only tests preimages of actual challenges and only on tapes
that select a genuine copy. -/
structure CopyCode (Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n))
    (u : J.Program) (sign : Bool) (k a : ℕ) where
  code : ℕ → (Augmented (width I f)).UniformQPT
  score : ∀ t, ∀ᶠ n in atTop, ∀ (x : Bits n) (tape : Tape I f n) c j,
    decode I f n tape = some (c,j) →
    success (f n) (f n x) (readAt J reflectionFor ideal u sign k a n c j (f n x)) ≤
      success (f n) (f n x) ((Augmented (width I f)).run (code t) n (tapeInput n (f n x) tape)) +
        inversePower n t

variable (R : FairInput M Augmented) (hashWidth : HonestArgumentCost.Polynomial F.input)

local notation "selectorBound" => width_polynomial I f hashWidth

/-- The generic fair-tape prefix turns the controlled copy code into an
original-model inverter. Padding has ideal score zero, so it requires
no approximation hypothesis. -/
def implementation (u : J.Program) (sign : Bool) (k a : ℕ)
    (code : CopyCode J reflectionFor ideal Augmented u sign k a) :
    V19PrecisionInverter.Implementation M f
      (V19HeavyPooledInversion.pooled I f (readAt J reflectionFor ideal u sign k a)) where
  machine t := R.sample (width I f) selectorBound (code.code t)
  score t := by
    filter_upwards [code.score t] with n close
    let μ := PMF.uniformOfFintype (Tape I f n)
    let machine := R.sample (width I f) selectorBound (code.code t)
    let idealRead := readAt J reflectionFor ideal u sign k a
    have atImage (x : Bits n) :
        success (f n) (f n x) (V19HeavyPooledInversion.pooled I f idealRead n (f n x)) ≤
          success (f n) (f n x) (M.run machine n (f n x)) + inversePower n t := by
      rw [← tape_average]
      change success (f n) (f n x) (μ.bind (tapeRead I f idealRead n (f n x))) ≤ _
      rw [show M.run machine n (f n x) = _ from R.run_sample _ _ _ _ _, success_bind, success_bind]
      apply average_le
      intro tape
      cases h : decode I f n tape with
      | none =>
        rw [tapeRead,h,Option.elim_none,success_abort]
        exact add_nonneg (success_nonneg _ _ _) (V19PublicModelAsymptotic.inverse_pos n t).le
      | some pair =>
        obtain ⟨c,j⟩ := pair
        rw [tapeRead,h,Option.elim_some]
        exact close x tape c j h
    change (inversionProbability f (V19HeavyPooledInversion.pooled I f idealRead) n).toReal ≤
      (inversionProbability f (M.run machine) n).toReal + inversePower n t
    rw [inversion_eq,inversion_eq]
    exact average_le _ _ _ _ atImage

include R hashWidth in
/-- Register exactly the calibrated endpoints for use by the native
commitment or argument theorem. -/
theorem interpreterRun (u : J.Program) (sign : Bool) (k a : ℕ)
    (code : CopyCode J reflectionFor ideal Augmented u sign k a) :
    V19NativePreparedCommitment.InterpreterRun (I := I) (f := f) (M := M)
      J u sign k a (2 * (cal).constant) (reflectionFor u) := by
  let endpoints := V19PaperInterpreter.endpoints J u sign k a (cal).constant (reflectionFor u) (cal).cfg
    (paperBound J reflectionFor ideal u sign k a)
  refine ⟨endpoints,⟨?_⟩⟩
  change V19PrecisionInverter.Implementation M f (family J reflectionFor ideal u sign k a).pooled
  rw [← readAt_pooled J reflectionFor ideal u sign k a]
  exact implementation J reflectionFor ideal R hashWidth u sign k a code

variable (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
  (estimates : V19FiniteGateCompiler.Estimates)
  (honest : efficient (V19PublicTheorem.protocol I.wire f))
  (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M)
    J reflectionFor (2 * (V19CHVIdealBound.calibration ideal).constant))
  (codes : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
    CopyCode J reflectionFor ideal Augmented u sign k a)

local notation "sem" => V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient
local notation "protocol" => V19PublicTheorem.protocol I.wire f

include R hashWidth hf estimates honest target codes in
/-- The calibrated commitment follows from selected-copy preimage scores
and generic fair-input closure in the original machine model. -/
theorem commitment : (sem).uniformClassicalP protocol ∧ PerfectlyCorrect protocol ∧
    StatisticallyHiding (sem).execution protocol ∧ CollapseBinding (sem).execution protocol :=
  V19NativePreparedCommitment.commitment hf estimates honest hashWidth (2 * (cal).constant)
    reflectionFor target (fun u sign k a =>
      interpreterRun J reflectionFor ideal R hashWidth u sign k a (codes u sign k a))

end
end OwfCommit.V19InverterTapeTheorem
