import V19InverterValidExecution

/-! The explicit-tape inverter tests the measured candidate against the
original challenge. The test is a classical readout of the same candidate
register, so trace-distance estimates pass through it and the fair averages. -/
namespace OwfCommit.V19InverterBornCode

open Matrix Filter ProverInstruments V19PublicKey NativeSenderOpening
open V19HeavyParentInstrument V19NativeCHVCompiler V19PooledInverterInstrument
open V19PooledInverterSynthesis V19InverterTapeTheorem V19InverterValidExecution
open SourceStopExecution
open scoped Classical ENNReal ComplexOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

open private OwfCommit.V19CHVJointOracle.labels_continue
  OwfCommit.V19CHVJointOracle.labels_pure from V19CHVJointOracle
open private OwfCommit.V19SourceInstrument.map_apply_injective from V19SourceInstrument

section ClassicalRegister

variable {X Y : Type} [Fintype X] [Fintype Y]

private abbrev axis (X : Type) [Fintype X] := Fintype.equivFin X

private theorem mass_one (μ : PMF X) : (∑ x, (μ x).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => μ.apply_ne_top i),
    ← tsum_fintype (L := SummationFilter.unconditional X), μ.tsum_coe, ENNReal.toReal_one]

/-- Store a measured label in its computational-basis register. -/
def register (μ : PMF X) : State (Fintype.card X) where
  density := Matrix.diagonal fun a => ((μ ((axis X).symm a)).toReal : ℂ)
  positive := Matrix.PosSemidef.diagonal (fun _ => RCLike.nonneg_iff.mpr ⟨ENNReal.toReal_nonneg,by simp⟩)
  normalized := by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum,
      (axis X).symm.sum_comp (fun x => (μ x).toReal), mass_one, Complex.ofReal_one]

theorem register_born (μ : PMF X) (a : X) :
    Quantum.basis (register μ) (axis X a) = μ a := by
  rw [Quantum.basis_apply]
  simp [register,ENNReal.ofReal_toReal,μ.apply_ne_top]

/-- Each basis label has one Kraus operator. It writes the computed
label to a clean output register and discards the old label. -/
private def writeKraus {d e : ℕ} (value : Fin d → Fin e) (a : Fin d) :
    Matrix (Fin e) (Fin d) ℂ :=
  Matrix.of fun i j => if i = value a ∧ j = a then 1 else 0

private theorem write_gram {d e : ℕ} (value : Fin d → Fin e) (a j k : Fin d) :
    ((writeKraus value a)ᴴ * writeKraus value a) j k =
      if j = a ∧ k = a then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (value a) (Finset.mem_univ _)]
  · by_cases hj : j = a <;> by_cases hk : k = a <;>
      simp [writeKraus,Matrix.conjTranspose_apply,hj,hk]
  · intro i _ hi
    simp [writeKraus,Matrix.conjTranspose_apply,hi]

def classicalChannel (read : X → Y) :
    OutputChannel.Channel (Fintype.card X) (Fintype.card Y) where
  rank := Fintype.card X
  kraus := writeKraus ((axis Y) ∘ read ∘ (axis X).symm)
  complete := by
    ext j k : 1
    rw [Matrix.sum_apply]
    simp only [write_gram]
    by_cases equal : j = k
    · subst k
      simp
    · have no (a : Fin (Fintype.card X)) : ¬ (j = a ∧ k = a) :=
        fun h => equal (h.1.trans h.2.symm)
      simp [no,equal]

private theorem write_entry {d e : ℕ} (value : Fin d → Fin e) (ρ : Operator d)
    (a : Fin d) (i j : Fin e) :
    (writeKraus value a * ρ * (writeKraus value a)ᴴ) i j =
      if i = value a ∧ j = value a then ρ a a else 0 := by
  have row : (writeKraus value a * ρ) i a = if i = value a then ρ a a else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · by_cases hi : i = value a <;> simp [writeKraus,hi]
    · intro k _ hk
      simp [writeKraus,hk]
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [row]
    by_cases hi : i = value a <;> by_cases hj : j = value a <;>
      simp [writeKraus,Matrix.conjTranspose_apply,hi,hj]
  · intro k _ hk
    simp [writeKraus,Matrix.conjTranspose_apply,hk]

theorem classicalChannel_register (read : X → Y) (μ : PMF X) :
    (classicalChannel read).apply (register μ).density = (register (μ.map read)).density := by
  ext i j : 1
  rw [OutputChannel.Channel.apply,Matrix.sum_apply]
  change (∑ a, (writeKraus ((axis Y) ∘ read ∘ (axis X).symm) a *
      Matrix.diagonal (fun k => ((μ ((axis X).symm k)).toReal : ℂ)) *
        (writeKraus ((axis Y) ∘ read ∘ (axis X).symm) a)ᴴ) i j) =
    Matrix.diagonal (fun k => (((μ.map read) ((axis Y).symm k)).toReal : ℂ)) i j
  simp only [write_entry,Matrix.diagonal_apply_eq,Function.comp_apply]
  by_cases equal : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,PMF.map_apply,tsum_fintype,
      ENNReal.toReal_sum (fun a _ => by split <;> simp [μ.apply_ne_top])]
    simp only [and_self,apply_ite ENNReal.toReal,ENNReal.toReal_zero,Complex.ofReal_sum]
    rw [← (axis X).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    have eq : i = axis Y (read ((axis X).symm a)) ↔ (axis Y).symm i = read ((axis X).symm a) := by
      rw [Equiv.symm_apply_eq]
    by_cases h : (axis Y).symm i = read ((axis X).symm a)
    · rw [ite_eq_left (eq.mpr h),ite_eq_left h]
    · simp only [ite_eq_right (fun ha => h (eq.mp ha)),ite_eq_right h,Complex.ofReal_zero]
  · rw [Matrix.diagonal_apply_ne _ equal]
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (fun h => equal (h.1.trans h.2.symm))

def basisLabels (ρ : State (Fintype.card X)) : PMF X :=
  (Quantum.basis ρ).map (axis X).symm

/-- Basis verification only reads the diagonal, even when the candidate
register still contains coherence. -/
theorem classicalChannel_basis (read : X → Y) (ρ : State (Fintype.card X)) :
    (classicalChannel read).apply ρ.density = (register ((basisLabels ρ).map read)).density := by
  rw [← classicalChannel_register]
  have entry (a : Fin (Fintype.card X)) : ρ.density a a = (register (basisLabels ρ)).density a a := by
    have mass : basisLabels ρ ((axis X).symm a) = Quantum.basis ρ a :=
      OwfCommit.V19SourceInstrument.map_apply_injective _ _ (axis X).symm.injective a
    have positive := Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := a))
    simp only [register,Matrix.diagonal_apply_eq,mass,Quantum.basis_apply,
      ENNReal.toReal_ofReal positive.1]
    exact Complex.ext (by simp) (by simp [positive.2])
  ext i j : 1
  rw [OutputChannel.Channel.apply,OutputChannel.Channel.apply,Matrix.sum_apply,Matrix.sum_apply]
  simp only [classicalChannel,write_entry,entry]

def stateView {d : ℕ} (p q : State d) : ReceiverViews where
  dim := d
  state b := (if b then q else p).density
  positive b := (if b then q else p).positive
  normalized b := (if b then q else p).normalized

def registerView (p q : PMF X) : ReceiverViews := stateView (register p) (register q)

theorem basisLabels_distance (p q : State (Fintype.card X)) :
    (registerView (basisLabels p) (basisLabels q)).traceDistance ≤ (stateView p q).traceDistance := by
  exact ((classicalChannel (id : X → X)).testsThrough
    (outer := registerView (basisLabels p) (basisLabels q)) (inner := stateView p q) (fun b => by
      cases b
      · simpa only [stateView,registerView,PMF.map_id,Bool.false_eq_true,ite_false] using
          (classicalChannel_basis id p).symm
      · simpa only [stateView,registerView,PMF.map_id,ite_true] using
          (classicalChannel_basis id q).symm)).distance_le

theorem register_basisLabels (μ : PMF X) : basisLabels (register μ) = μ := by
  ext x
  obtain ⟨a,rfl⟩ := (axis X).symm.surjective x
  rw [basisLabels, OwfCommit.V19SourceInstrument.map_apply_injective _ _ (axis X).symm.injective]
  simpa only [Equiv.apply_symm_apply] using register_born μ ((axis X).symm a)

/-- Trace distance contracts under writing the classical readout. -/
theorem register_dataProcessing (read : X → Y) (p q : PMF X) :
    (registerView (p.map read) (q.map read)).traceDistance ≤ (registerView p q).traceDistance := by
  exact ((classicalChannel read).testsThrough (outer := registerView (p.map read) (q.map read))
    (inner := registerView p q) (fun b => by
      cases b <;> exact (classicalChannel_register read _).symm)).distance_le

private def trueEffect : Operator (Fintype.card Bool) :=
  Matrix.diagonal fun a => if a = axis Bool true then 1 else 0

private theorem trueEffect_positive : trueEffect.PosSemidef := by
  unfold trueEffect
  apply Matrix.PosSemidef.diagonal
  intro a
  change (0 : ℂ) ≤ if a = axis Bool true then 1 else 0
  split <;> simp

private theorem trueEffect_complement : (1 - trueEffect).PosSemidef := by
  rw [trueEffect,← Matrix.diagonal_one,Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro a
  change 0 ≤ (1 : ℂ) - (if a = axis Bool true then 1 else 0)
  split <;> simp

theorem register_true (μ : PMF Bool) :
    (trueEffect * (register μ).density).trace.re = (μ true).toReal := by
  rw [trueEffect,register,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [ite_mul]

theorem readout_traceBound (p q : PMF X) (read : X → Bool) :
    ENNReal.ofReal |((p.map read) true).toReal - ((q.map read) true).toReal| ≤
      (registerView p q).traceDistance := by
  let V := registerView (p.map read) (q.map read)
  have h := V.effectGap_abs_le_traceDistance trueEffect trueEffect_positive trueEffect_complement
  rw [V.effectGap_eq_acceptanceDifference] at h
  change ENNReal.ofReal |(trueEffect * (register (p.map read)).density).trace.re -
    (trueEffect * (register (q.map read)).density).trace.re| ≤ V.traceDistance at h
  rw [register_true,register_true] at h
  exact h.trans (register_dataProcessing read p q)

end ClassicalRegister

section VerifiedDispatch

/-- Preserve the measured candidate and compute the verifier's Boolean
answer in a separate classical output field. -/
def verifyProgram {n m d : ℕ} (f : Bits n → Bits m) (y : Bits m)
    (P : Program (Option (Bits n)) d) : Program (Option (Bits n) × Bool) d :=
  P.continueWith (fun candidate => Program.pure (candidate,accepts f y candidate) d)

theorem verifyProgram_law {n m d : ℕ} (f : Bits n → Bits m) (y : Bits m)
    (P : Program (Option (Bits n)) d) (ρ : State d) :
    V19CHVJointOracle.labels (verifyProgram f y P) ρ =
      (V19CHVJointOracle.labels P ρ).map (fun candidate => (candidate,accepts f y candidate)) := by
  rw [verifyProgram,OwfCommit.V19CHVJointOracle.labels_continue]
  simp_rw [OwfCommit.V19CHVJointOracle.labels_pure]
  simp only [V19CHVJointOracle.labels,PMF.map_comp]
  rfl

theorem verifyProgram_retains {n m d : ℕ} (f : Bits n → Bits m) (y : Bits m)
    (P : Program (Option (Bits n)) d) (ρ : State d) :
    ((verifyProgram f y P).run ρ).map (fun row => (row.1.1,row.2)) = P.run ρ := by
  rw [verifyProgram,Program.run_continueWith,PMF.map_bind]
  simp only [Program.run_pure,PMF.pure_map]
  exact PMF.bind_pure _

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+} (S : Family I f sign k a C)

/-- Run the actual explicit-tape dispatch and verify only the candidate
it measures. An invalid tape yields rejection. -/
def verifiedDispatch (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) :
    Program (Option (Bits n) × Bool) ((native S).dim n) :=
  verifyProgram (f n) y ((nativeCopies I f S).dispatch n y tape)

theorem verifiedDispatch_law (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) :
    V19CHVJointOracle.labels (verifiedDispatch I f S n y tape) ((native S).initial n) =
      (nativeRun I f S n y tape).map (fun candidate => (candidate,accepts (f n) y candidate)) :=
  verifyProgram_law _ _ _ _

theorem verifiedDispatch_candidate (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) :
    (V19CHVJointOracle.labels (verifiedDispatch I f S n y tape) ((native S).initial n)).map Prod.fst =
      nativeRun I f S n y tape := by
  rw [verifiedDispatch_law,PMF.map_comp]
  exact PMF.map_id _

theorem verifiedDispatch_invalid (n : ℕ) (y : Bits (d n)) (tape : Tape I f n)
    (invalid : decode I f n tape = none) :
    V19CHVJointOracle.labels (verifiedDispatch I f S n y tape) ((native S).initial n) =
      PMF.pure (none,false) := by
  rw [verifiedDispatch_law,nativeRun_law]
  simp [tapeRead,invalid,PMF.pure_map,accepts]

theorem verifiedDispatch_selected (n : ℕ) (y : Bits (d n)) (p : Copy I f n) :
    V19CHVJointOracle.labels (verifiedDispatch I f S n y (encode I f n p)) ((native S).initial n) =
      ((native S).readAt n p.1 p.2 y).map (fun candidate => (candidate,accepts (f n) y candidate)) := by
  rw [verifiedDispatch_law,nativeRun,native_tape_dispatch]

def successRegister (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) :
    State (Fintype.card Bool) :=
  register ((V19CHVJointOracle.labels (verifiedDispatch I f S n y tape) ((native S).initial n)).map Prod.snd)

theorem successRegister_channel (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) :
    (successRegister I f S n y tape).density =
      (classicalChannel (accepts (f n) y)).apply (register (nativeRun I f S n y tape)).density := by
  rw [classicalChannel_register]
  unfold successRegister
  rw [verifiedDispatch_law,PMF.map_comp]
  rfl

theorem successRegister_born (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) :
    (Quantum.basis (successRegister I f S n y tape) (axis Bool true)).toReal =
      success (f n) y (nativeRun I f S n y tape) := by
  unfold successRegister
  rw [register_born,verifiedDispatch_law,PMF.map_comp]
  rfl

theorem selected_born (n : ℕ) (y : Bits (d n)) (p : Copy I f n) :
    let P := (native S).copy n p.1 p.2 y
    (Quantum.basis (successRegister I f S n y (encode I f n p)) (axis Bool true)).toReal =
      ∑ a : P.Path, if accepts (f n) y (P.report a)
        then (Quantum.law P.instrument ((native S).initial n) a).toReal else 0 := by
  rw [successRegister_born]
  exact native_tape_success I f S n y p

end VerifiedDispatch

section Averaging

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

abbrev TapeLaw (n : ℕ) := Bits (d n) → Tape I f n → PMF (Option (Bits n))

/-- Average over the true challenge image and the independent genuine
tape. The challenge sampler still draws a uniform original input. -/
def validAverage (n : ℕ) (value : Bits (d n) → Tape I f n → ℝ) : ℝ :=
  ∑ x : Bits n, ((PMF.uniformOfFintype (Bits n)) x).toReal *
    ∑ t : ValidTape I f n, ((PMF.uniformOfFintype (ValidTape I f n)) t).toReal * value (f n x) t.val

theorem validAverage_over_copies (n : ℕ) (value : Bits (d n) → Tape I f n → ℝ) :
    validAverage I f n value =
      ∑ x : Bits n, ((PMF.uniformOfFintype (Bits n)) x).toReal *
        ∑ p : Copy I f n, ((PMF.uniformOfFintype (Copy I f n)) p).toReal * value (f n x) (encode I f n p) := by
  unfold validAverage
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  rw [← (validEquiv I f n).sum_comp]
  simp only [validEquiv,Equiv.coe_fn_mk,PMF.uniformOfFintype_apply,Fintype.card_congr (validEquiv I f n)]

private theorem validAverage_mono (n : ℕ) (v w : Bits (d n) → Tape I f n → ℝ)
    (le : ∀ (x : Bits n) (t : ValidTape I f n), v (f n x) t.val ≤ w (f n x) t.val) :
    validAverage I f n v ≤ validAverage I f n w := by
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply Finset.sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (le x t) ENNReal.toReal_nonneg

private theorem validAverage_add (n : ℕ) (v w : Bits (d n) → Tape I f n → ℝ) :
    validAverage I f n (fun y t => v y t + w y t) =
      validAverage I f n v + validAverage I f n w := by
  simp only [validAverage,mul_add,Finset.sum_add_distrib]

def candidateError (n : ℕ) (p q : TapeLaw I f n) : ℝ :=
  validAverage I f n (fun y t => (registerView (p y t) (q y t)).traceDistance.toReal)

def successError (n : ℕ) (p q : TapeLaw I f n) : ℝ :=
  validAverage I f n (fun y t =>
    (registerView ((p y t).map (accepts (f n) y)) ((q y t).map (accepts (f n) y))).traceDistance.toReal)

private theorem registerView_distance_finite {X : Type} [Fintype X] (p q : PMF X) :
    (registerView p q).traceDistance ≠ ⊤ := ENNReal.ofReal_ne_top

theorem successError_le_candidateError (n : ℕ) (p q : TapeLaw I f n) :
    successError I f n p q ≤ candidateError I f n p q := by
  apply validAverage_mono
  intro x t
  exact ENNReal.toReal_mono (registerView_distance_finite _ _)
    (register_dataProcessing (accepts (f n) (f n x)) _ _)

theorem validScore_le_successError (n : ℕ) (p q : TapeLaw I f n) :
    validScore I f n p ≤ validScore I f n q + successError I f n p q := by
  change validAverage I f n (fun y t => success (f n) y (p y t)) ≤
    validAverage I f n (fun y t => success (f n) y (q y t)) + _
  rw [successError,← validAverage_add]
  apply validAverage_mono
  intro x t
  let y := f n x
  let read := accepts (f n) y
  let μ := (p y t.val).map read
  let ν := (q y t.val).map read
  have h := readout_traceBound μ ν id
  rw [PMF.map_id,PMF.map_id] at h
  have error : |(μ true).toReal - (ν true).toReal| ≤ (registerView μ ν).traceDistance.toReal := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono (registerView_distance_finite μ ν) h
  change (μ true).toReal ≤ (ν true).toReal + (registerView μ ν).traceDistance.toReal
  linarith [le_abs_self ((μ true).toReal - (ν true).toReal)]

theorem validScore_le_candidateError (n : ℕ) (p q : TapeLaw I f n) :
    validScore I f n p ≤ validScore I f n q + candidateError I f n p q := by
  calc
    validScore I f n p ≤ validScore I f n q + successError I f n p q :=
      validScore_le_successError I f n p q
    _ ≤ _ := add_le_add le_rfl (successError_le_candidateError I f n p q)

variable {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+} (S : Family I f sign k a C)

theorem native_valid_Born (n : ℕ) :
    validScore I f n (nativeRun I f S n) =
      validAverage I f n (fun y tape => (Quantum.basis (successRegister I f S n y tape) (axis Bool true)).toReal) := by
  simp only [validScore,validAverage,successRegister_born]

end Averaging

section RegisteredCode

attribute [local irreducible] V19Grid.schedule V19InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n))
  (u : J.Program) (sign : Bool) (k a : ℕ)

local notation "nativeLaw" => nativeRun I f (V19InverterTapeTheorem.family J reflectionFor ideal u sign k a)
local notation "machineLaw" => fun code n y tape => (Augmented (width I f)).run code n (tapeInput n y tape)

/-- Certify closeness of the entire measured candidate register, including
abort. The verifier and its success probability are derived afterward. -/
structure CandidateCode where
  code : ℕ → (Augmented (width I f)).UniformQPT
  distance : ∀ precision, ∀ᶠ n in atTop,
    candidateError I f n (nativeLaw n) (machineLaw (code precision) n) ≤ inversePower n precision

/-- A certification on the clean readout bit also suffices when the two
registers are obtained by verifying the actual measured candidates. -/
def averageCodeOfSuccessDistance
    (code : ℕ → (Augmented (width I f)).UniformQPT)
    (distance : ∀ precision, ∀ᶠ n in atTop,
      successError I f n (nativeLaw n) (machineLaw (code precision) n) ≤ inversePower n precision) :
    AverageCode I f J reflectionFor ideal Augmented u sign k a where
  code := code
  score precision := by
    filter_upwards [distance precision] with n close
    let p := nativeLaw n
    let q := machineLaw (code precision) n
    change validScore I f n p ≤ validScore I f n q + inversePower n precision
    calc
      validScore I f n p ≤ validScore I f n q + successError I f n p q :=
        validScore_le_successError I f n p q
      _ ≤ _ := add_le_add le_rfl close

def CandidateCode.averageCode (S : CandidateCode I f J reflectionFor ideal Augmented u sign k a) :
    AverageCode I f J reflectionFor ideal Augmented u sign k a :=
  averageCodeOfSuccessDistance I f J reflectionFor ideal Augmented u sign k a S.code (by
    intro precision
    filter_upwards [S.distance precision] with n close
    exact (successError_le_candidateError I f n _ _).trans close)

/-- A compiler can compare its quantum output register before the final
basis read. The registered machine returns the labels of that read. -/
structure QuantumCode where
  code : ℕ → (Augmented (width I f)).UniformQPT
  output : ℕ → (n : ℕ) → Bits (d n) → Tape I f n → State (Fintype.card (Option (Bits n)))
  measured : ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (t : ValidTape I f n),
    machineLaw (code precision) n (f n x) t.val = basisLabels (output precision n (f n x) t.val)
  distance : ∀ precision, ∀ᶠ n in atTop,
    validAverage I f n (fun y t => (stateView (register (nativeLaw n y t))
      (output precision n y t)).traceDistance.toReal) ≤ inversePower n precision

def QuantumCode.candidateCode (S : QuantumCode I f J reflectionFor ideal Augmented u sign k a) :
    CandidateCode I f J reflectionFor ideal Augmented u sign k a where
  code := S.code
  distance precision := by
    filter_upwards [S.measured precision,S.distance precision] with n measured distance
    apply le_trans _ distance
    apply validAverage_mono
    intro x t
    let y := f n x
    have contract := basisLabels_distance (register (nativeLaw n y t.val)) (S.output precision n y t.val)
    rw [register_basisLabels, ← measured x t] at contract
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top contract

def QuantumCode.averageCode (S : QuantumCode I f J reflectionFor ideal Augmented u sign k a) :
    AverageCode I f J reflectionFor ideal Augmented u sign k a :=
  CandidateCode.averageCode I f J reflectionFor ideal Augmented u sign k a
    (S.candidateCode I f J reflectionFor ideal Augmented u sign k a)

end RegisteredCode

end
end OwfCommit.V19InverterBornCode
