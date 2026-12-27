import OwfCommit.OneWayness.InverterBornCode

/-! Compose local channel errors along the selected tape's concrete word.
The output decoder acts on the last quantum state before its basis read. -/
namespace OwfCommit.InverterGateError

open Matrix Filter ProverInstruments InverterBornCode InverterValidExecution
open PublicHashKey NativeSenderOpening NativeCHVCompiler PooledInverterInstrument
open PooledInverterSynthesis InverterTapeTheorem
open scoped Classical ENNReal ComplexOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

set_option allowUnsafeReducibility true in
attribute [local reducible] InverterBornCode.stateView

def distance {d : ℕ} (p q : State d) : ℝ := (stateView p q).traceDistance.toReal

private theorem trace_finite (v : ReceiverViews) : v.traceDistance ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private theorem effect_gap {d : ℕ} (p q : State d) (T : Operator d)
    (pos : T.PosSemidef) (comp : (1 - T).PosSemidef) :
    |(T * p.density).trace.re - (T * q.density).trace.re| ≤ distance p q := by
  have h := (stateView p q).effectGap_abs_le_traceDistance T pos comp
  rw [ReceiverViews.effectGap_eq_acceptanceDifference] at h
  change ENNReal.ofReal |(T * p.density).trace.re - (T * q.density).trace.re| ≤ _ at h
  simpa only [distance,ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono (trace_finite _) h

theorem distance_self {d : ℕ} (p : State d) : distance p p = 0 := by
  have zero : (stateView p p).traceDistance ≤ 0 := by
    apply ReceiverViews.traceDistance_le_of_all_effects
    intro T _ _
    rw [ReceiverViews.effectGap_eq_acceptanceDifference]
    change ENNReal.ofReal |(T * p.density).trace.re - (T * p.density).trace.re| ≤ 0
    simp
  simp only [distance,le_antisymm zero bot_le,ENNReal.toReal_zero]

theorem distance_triangle {d : ℕ} (p q r : State d) :
    distance p r ≤ distance p q + distance q r := by
  have bound : (stateView p r).traceDistance ≤ ENNReal.ofReal (distance p q + distance q r) := by
    apply ReceiverViews.traceDistance_le_of_all_effects
    intro T hp hc
    rw [ReceiverViews.effectGap_eq_acceptanceDifference]
    change ENNReal.ofReal |(T * p.density).trace.re - (T * r.density).trace.re| ≤ _
    apply ENNReal.ofReal_le_ofReal
    exact (abs_sub_le _ ((T * q.density).trace.re) _).trans
      (add_le_add (effect_gap p q T hp hc) (effect_gap q r T hp hc))
  have nonnegative : 0 ≤ distance p q + distance q r :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have real := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_ofReal nonnegative] at real
  exact real

def evolve {d e : ℕ} (C : OutputChannel.Channel d e) (p : State d) : State e where
  density := C.apply p.density
  positive := C.apply_pos p.positive
  normalized := (C.trace_apply _).trans p.normalized

theorem distance_channel {d e : ℕ} (C : OutputChannel.Channel d e) (p q : State d) :
    distance (evolve C p) (evolve C q) ≤ distance p q := by
  have through := C.testsThrough (outer := stateView (evolve C p) (evolve C q))
    (inner := stateView p q) (fun b => by cases b <;> rfl)
  exact ENNReal.toReal_mono (trace_finite _) through.distance_le

/-- A local implementation certificate compares a single ideal gate
with its implemented channel on the same incoming state. -/
structure PairedChannel (d e : ℕ) where
  ideal : OutputChannel.Channel d e
  actual : OutputChannel.Channel d e
  error : ℝ
  nonneg : 0 ≤ error
  localError : ∀ p : State d, distance (evolve ideal p) (evolve actual p) ≤ error

theorem PairedChannel.step {d e : ℕ} (G : PairedChannel d e) (p q : State d) :
    distance (evolve G.ideal p) (evolve G.actual q) ≤ G.error + distance p q :=
  (distance_triangle (evolve G.ideal p) (evolve G.actual p) (evolve G.actual q)).trans
    (add_le_add (G.localError p) (distance_channel G.actual p q))

def idealRun {d : ℕ} : List (PairedChannel d d) → State d → State d
  | [], p => p
  | g :: tail, p => idealRun tail (evolve g.ideal p)

def actualRun {d : ℕ} : List (PairedChannel d d) → State d → State d
  | [], p => p
  | g :: tail, p => actualRun tail (evolve g.actual p)

def wordError {d : ℕ} (word : List (PairedChannel d d)) : ℝ :=
  (word.map PairedChannel.error).sum

/-- Gate errors add along the concrete word in execution order. -/
theorem word_distance {d : ℕ} (word : List (PairedChannel d d)) (p q : State d) :
    distance (idealRun word p) (actualRun word q) ≤ distance p q + wordError word := by
  induction word generalizing p q with
  | nil => simp [idealRun,actualRun,wordError]
  | cons g tail ih =>
    change distance (idealRun tail (evolve g.ideal p)) (actualRun tail (evolve g.actual q)) ≤
      distance p q + (g.error + wordError tail)
    exact (ih _ _).trans (by linarith only [g.step p q])

structure Execution (w e : ℕ) where
  fresh : State w
  word : List (PairedChannel w w)
  readout : PairedChannel w e

def Execution.ideal {w e : ℕ} (C : Execution w e) : State e :=
  evolve C.readout.ideal (idealRun C.word C.fresh)

def Execution.actual {w e : ℕ} (C : Execution w e) : State e :=
  evolve C.readout.actual (actualRun C.word C.fresh)

def Execution.error {w e : ℕ} (C : Execution w e) : ℝ := C.readout.error + wordError C.word

theorem Execution.distance_le {w e : ℕ} (C : Execution w e) :
    distance C.ideal C.actual ≤ C.error := by
  have h := C.readout.step (idealRun C.word C.fresh) (actualRun C.word C.fresh)
  have word := word_distance C.word C.fresh C.fresh
  rw [distance_self,zero_add] at word
  exact h.trans (add_le_add le_rfl word)

private theorem wordError_le {w : ℕ} (word : List (PairedChannel w w)) (ε : ℝ)
    (h : ∀ g ∈ word, g.error ≤ ε) : wordError word ≤ (word.length : ℝ) * ε := by
  induction word with
  | nil => simp [wordError]
  | cons g tail ih =>
    change g.error + wordError tail ≤ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm ((tail.length : ℝ) * ε)]
    exact add_le_add (h g List.mem_cons_self) (ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')))

/-- At most a polynomial number of gates, including the readout, are
charged. Choosing the extra precision equal to its degree covers the sum. -/
theorem Execution.precision {w e : ℕ} (C : Execution w e) (n t degree : ℕ)
    (count : C.word.length + 1 ≤ (n+1)^degree)
    (gate : ∀ g ∈ C.word, g.error ≤ inversePower n (t + degree))
    (read : C.readout.error ≤ inversePower n (t + degree)) :
    C.error ≤ inversePower n t := by
  have scale := PublicModelAsymptotic.inverse_pos n (t+degree)
  have ct : (C.word.length : ℝ) + 1 ≤ ((n+1 : ℕ) : ℝ)^degree := by exact_mod_cast count
  calc
    _ ≤ inversePower n (t+degree) + (C.word.length : ℝ) * inversePower n (t+degree) :=
      add_le_add read (wordError_le _ _ gate)
    _ = ((C.word.length : ℝ)+1) * inversePower n (t+degree) := by ring
    _ ≤ ((n+1 : ℕ) : ℝ)^degree * inversePower n (t+degree) :=
      mul_le_mul_of_nonneg_right ct scale.le
    _ = inversePower n t := by
      unfold inversePower
      rw [pow_add,inv_pow,inv_pow]
      have hn : ((n+1 : ℕ) : ℝ)^degree ≠ 0 := by positivity
      field_simp

section CopyCompilation

attribute [local irreducible] ProtocolGrid.schedule InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n))
  (u : J.Program) (sign : Bool) (k a : ℕ)

local notation "family" => InverterTapeTheorem.family J reflectionFor ideal u sign k a
local notation "nativeLaw" => nativeRun I f family
local notation "machineLaw" => fun code n y tape =>
  (Augmented (width I f)).run code n (tapeInput n y tape)

private theorem native_encoded (n : ℕ) (y : Bits (d n)) (p : Copy I f n) :
    nativeLaw n y (encode I f n p) = (native family).readAt n p.1 p.2 y :=
  native_tape_dispatch I f family n y p

/-- A registered explicit-tape program supplies the initialized word
for each genuine copy. The ideal word ends at the native candidate
register, and the actual word ends at the machine's basis readout.
Only the charged local errors enter the numeric certificate. -/
structure NativeCopyCode where
  code : ℕ → (Augmented (width I f)).UniformQPT
  workspace : ℕ → ℕ → ℕ
  copy : (precision n : ℕ) → Bits (d n) → Copy I f n →
    Execution (workspace precision n) (Fintype.card (Option (Bits n)))
  idealCopy : ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
    (copy precision n (f n x) p).ideal = register ((native family).readAt n p.1 p.2 (f n x))
  actualCopy : ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
    machineLaw (code precision) n (f n x) (encode I f n p) =
      basisLabels (copy precision n (f n x) p).actual

structure CopyCompilation extends NativeCopyCode I f J reflectionFor ideal Augmented u sign k a where
  budget : ∀ precision, ∀ᶠ n in atTop,
    (∑ x : Bits n, ((PMF.uniformOfFintype (Bits n)) x).toReal *
      ∑ p : Copy I f n, ((PMF.uniformOfFintype (Copy I f n)) p).toReal *
        (copy precision n (f n x) p).error) ≤ inversePower n precision

/-- The verifier can charge each local gate and the final readout at the
requested precision plus the exponent of the gate-count bound. -/
structure LocalCompilation extends NativeCopyCode I f J reflectionFor ideal Augmented u sign k a where
  localBudget : ∀ precision, ∃ degree : ℕ, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
    let E := copy precision n (f n x) p
    E.word.length + 1 ≤ (n+1)^degree ∧
    (∀ g ∈ E.word, g.error ≤ inversePower n (precision + degree)) ∧
    E.readout.error ≤ inversePower n (precision + degree)

open private OwfCommit.SequentialSoundness.sum_real from OwfCommit.Arguments.Soundness.SequentialSoundness

private theorem mean_le {α : Type*} [Fintype α] (μ : PMF α) (v : α → ℝ) (b : ℝ) (h : ∀ i, v i ≤ b) :
    (∑ i, (μ i).toReal * v i) ≤ b := by
  calc
    _ ≤ ∑ i, (μ i).toReal * b :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg)
    _ = b := by rw [← Finset.sum_mul,OwfCommit.SequentialSoundness.sum_real,one_mul]

variable {I f J reflectionFor ideal Augmented u sign k a}

def LocalCompilation.toCopy (S : LocalCompilation I f J reflectionFor ideal Augmented u sign k a) :
    CopyCompilation I f J reflectionFor ideal Augmented u sign k a where
  toNativeCopyCode := S.toNativeCopyCode
  budget precision := by
    obtain ⟨degree,bound⟩ := S.localBudget precision
    filter_upwards [bound] with n h
    apply mean_le
    intro x
    apply mean_le
    intro p
    obtain ⟨count,gate,read⟩ := h x p
    exact (S.copy precision n (f n x) p).precision n precision degree count gate read

def CopyCompilation.output (S : CopyCompilation I f J reflectionFor ideal Augmented u sign k a)
    (precision n : ℕ) (y : Bits (d n)) (tape : Tape I f n) :
    State (Fintype.card (Option (Bits n))) :=
  (decode I f n tape).elim (register (PMF.pure none)) (fun p => (S.copy precision n y p).actual)

theorem CopyCompilation.output_encoded (S : CopyCompilation I f J reflectionFor ideal Augmented u sign k a)
    (precision n : ℕ) (y : Bits (d n)) (p : Copy I f n) :
    S.output precision n y (encode I f n p) = (S.copy precision n y p).actual := by
  simp only [CopyCompilation.output,decode_encode,Option.elim_some]

theorem CopyCompilation.output_invalid (S : CopyCompilation I f J reflectionFor ideal Augmented u sign k a)
    (precision n : ℕ) (y : Bits (d n)) (tape : Tape I f n) (invalid : decode I f n tape = none) :
    S.output precision n y tape = register (PMF.pure none) := by
  simp only [CopyCompilation.output,invalid,Option.elim_none]

def CopyCompilation.quantumCode (S : CopyCompilation I f J reflectionFor ideal Augmented u sign k a) :
    QuantumCode I f J reflectionFor ideal Augmented u sign k a where
  code := S.code
  output := S.output
  measured precision := by
    filter_upwards [S.actualCopy precision] with n actual
    intro x t
    obtain ⟨p,rfl⟩ := (validEquiv I f n).surjective t
    change machineLaw (S.code precision) n (f n x) (encode I f n p) =
      basisLabels (S.output precision n (f n x) (encode I f n p))
    rw [S.output_encoded]
    exact actual x p
  distance precision := by
    filter_upwards [S.idealCopy precision,S.budget precision] with n correct budget
    rw [validAverage_over_copies]
    apply le_trans _ budget
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    change distance (register (nativeLaw n (f n x) (encode I f n p)))
      (S.output precision n (f n x) (encode I f n p)) ≤ (S.copy precision n (f n x) p).error
    rw [S.output_encoded,native_encoded,← correct x p]
    exact (S.copy precision n (f n x) p).distance_le

/-- The additive per-gate bound supplies the main theorem's measured
average, through the actual selected tape and original challenge. -/
def CopyCompilation.averageCode (S : CopyCompilation I f J reflectionFor ideal Augmented u sign k a) :
    AverageCode I f J reflectionFor ideal Augmented u sign k a :=
  QuantumCode.averageCode I f J reflectionFor ideal Augmented u sign k a S.quantumCode

end CopyCompilation

end
end OwfCommit.InverterGateError
