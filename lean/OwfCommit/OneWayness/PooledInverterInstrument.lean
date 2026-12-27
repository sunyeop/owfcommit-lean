import OwfCommit.Extraction.CHV.StrategyCoins
import OwfCommit.OneWayness.InverterInstrument
import OwfCommit.OneWayness.PrecisionInverter

/-! Compose the two actual fair-bit selectors with the local challenge
instruments. Averaging preserves a common additive score error, including
the abort positions from both selectors. -/
namespace OwfCommit.PooledInverterInstrument

open Filter ProverInstruments HeavyParentInstrument PendingSelection PublicHashKey
open scoped Classical ComplexOrder ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

private abbrev calendar := ProtocolGrid.schedule I.wire f
abbrev Component (n : ℕ) := Fin ((calendar I f).componentsPred n+1)
abbrev Repetition (n : ℕ) := Fin ((calendar I f).repetitionsPred n+1)

/-- With a common fresh register at each length, the controller invokes
only the program of the selected copy. -/
structure Instruments where
  dim : ℕ → ℕ
  initial : ∀ n, State (dim n)
  copy : ∀ n, Component I f n → Repetition I f n → Bits (d n) → Program (Option (Bits n)) (dim n)

variable {I f}

def Instruments.readAt (K : Instruments I f) (n : ℕ) : HeavyPooledInversion.Local I f n :=
  fun c j y => CHVJointOracle.labels (K.copy n c j y) (K.initial n)

def Instruments.program (K : Instruments I f) (n : ℕ) (y : Bits (d n)) : Program (Option (Bits n)) (K.dim n) :=
  CHVStrategyCoins.choose fun c => CHVStrategyCoins.choose fun j => K.copy n c j y

def Instruments.read (K : Instruments I f) : InverterLaw d :=
  fun n y => CHVJointOracle.labels (K.program n y) (K.initial n)

theorem choose_labels {A : Type} {m dim : ℕ} (K : Fin m → Program (Option A) dim) (ρ : State dim) :
    CHVJointOracle.labels (CHVStrategyCoins.choose K) ρ =
      paddedTrial none (fun i => CHVJointOracle.labels (K i) ρ) := by
  unfold CHVJointOracle.labels
  rw [CHVStrategyCoins.choose_run,paddedTrial_map]

theorem Instruments.pooled_law (K : Instruments I f) :
    K.read = HeavyPooledInversion.pooled I f K.readAt := by
  funext n y
  unfold Instruments.read Instruments.program HeavyPooledInversion.pooled
  simp_rw [choose_labels]
  rfl

/-- The padded copy weights sum to at most one, so the pooled score can
lose at most the same additive error as each individual copy. -/
theorem pooled_score (ideal actual : ∀ n, HeavyPooledInversion.Local I f n) (n : ℕ) (ε : ℝ)
    (nonneg : 0 ≤ ε) (localScore : ∀ c j,
      (HeavyPooledInversion.experiment (f n) (ideal n c j) true).toReal ≤
        (HeavyPooledInversion.experiment (f n) (actual n c j) true).toReal + ε) :
    (inversionProbability f (HeavyPooledInversion.pooled I f ideal) n).toReal ≤
      (inversionProbability f (HeavyPooledInversion.pooled I f actual) n).toReal + ε := by
  let P := (OrderedPublic.publicCount I f n : ℝ) * OrderedPublic.repetitionCount I f n
  have Ppos : 0 < P := by
    unfold P OrderedPublic.publicCount OrderedPublic.repetitionCount padded
    positivity
  have size : (Fintype.card (Component I f n) : ℝ) * Fintype.card (Repetition I f n) ≤ P := by
    dsimp only [P,OrderedPublic.publicCount,OrderedPublic.repetitionCount]
    simp only [Component,Repetition,Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul (le_padded ((calendar I f).componentsPred n+1))
      (le_padded ((calendar I f).repetitionsPred n+1))
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Component I f n))) (fun c _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Repetition I f n))) (fun j _ => localScore c j))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  rw [HeavyPooledInversion.mass I f ideal n,HeavyPooledInversion.mass I f actual n] at H
  apply (mul_le_mul_iff_right₀ Ppos).mp
  rw [mul_add]
  calc
    _ ≤ P * (inversionProbability f (HeavyPooledInversion.pooled I f actual) n).toReal +
        ((Fintype.card (Component I f n) : ℝ) * Fintype.card (Repetition I f n)) * ε := by
      simpa only [P,mul_comm,mul_left_comm,mul_assoc] using H
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right size nonneg)

variable {M : ComputationModel d}

/-- At each fixed precision, the original machine executes the two
selectors with compiled local instruments. Only the individual
preimage-check scores are compared with the ideal laws. -/
structure Synthesis (M : ComputationModel d) (ideal : ∀ n, HeavyPooledInversion.Local I f n) where
  compiled : ℕ → Instruments I f
  machine : ℕ → M.UniformQPT
  runs : ∀ t, ∀ᶠ n in atTop, ∀ y, M.run (machine t) n y = (compiled t).read n y
  localScore : ∀ t, ∀ᶠ n in atTop, ∀ c j,
    (HeavyPooledInversion.experiment (f n) (ideal n c j) true).toReal ≤
      (HeavyPooledInversion.experiment (f n) ((compiled t).readAt n c j) true).toReal + inversePower n t

def Synthesis.implementation {ideal : ∀ n, HeavyPooledInversion.Local I f n} (S : Synthesis M ideal) :
    PrecisionInverter.Implementation M f (HeavyPooledInversion.pooled I f ideal) where
  machine := S.machine
  score t := by
    filter_upwards [S.runs t,S.localScore t] with n runs localScore
    have law : inversionProbability f (M.run (S.machine t)) n =
        inversionProbability f ((S.compiled t).read) n := by
      unfold inversionProbability
      simp only [runs]
    rw [law,(S.compiled t).pooled_law]
    exact pooled_score ideal (S.compiled t).readAt n _ (PublicModelAsymptotic.inverse_pos n t).le localScore

section Native

attribute [local irreducible] ProtocolGrid.schedule
set_option quotPrecheck false

variable {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+}
  (S : NativeCHVCompiler.Family I f sign k a C)

private structure Length (n : ℕ) where
  dim : ℕ
  initial : State dim
  copy : Component I f n → Repetition I f n → Bits (d n) → Program (Option (Bits n)) dim

private def Length.labels {n : ℕ} (L : Length (I := I) (f := f) n)
    (c : Component I f n) (j : Repetition I f n) (y : Bits (d n)) : PMF (Option (Bits n)) :=
  CHVJointOracle.labels (L.copy c j y) L.initial

/-- Each normal copy runs the native challenge instrument on the same
fresh recorder register. The short-length branch returns failure. -/
private def nativeLength (n : ℕ) : Length (I := I) (f := f) n :=
  if h : (calendar I f).normal n = true then
    let X := (S.measured.input n h).native
    { dim := X.recorder.circuit.memory
      initial := X.recorder.circuit.initial
      copy := fun c j y =>
        let endpoint := S.endpoint n h c j
        InverterInstrument.challenge X c j endpoint.context endpoint.queries y }
  else
    { dim := 1
      initial := ⟨1,Matrix.PosSemidef.one,by simp⟩
      copy := fun _ _ _ => Program.pure none _ }

def native : Instruments I f where
  dim n := (nativeLength S n).dim
  initial n := (nativeLength S n).initial
  copy n := (nativeLength S n).copy

theorem native_readAt : (native S).readAt = S.measured.read := by
  funext n c j y
  change (nativeLength S n).labels c j y = _
  unfold nativeLength
  by_cases h : (calendar I f).normal n = true
  · rw [dite_eq_left h,MeasuredCHVFamily.Family.read_normal _ n h]
    exact InverterInstrument.challenge_law ..
  · rw [dite_eq_right h]
    simp only [Length.labels,MeasuredCHVFamily.Family.read,dite_eq_right h,
      CHVJointOracle.labels,Program.run_pure,PMF.pure_map]

theorem native_law : (native S).read = S.pooled := by
  rw [Instruments.pooled_law,native_readAt]
  rfl

/-- Register implementations of the composed native challenge program
at each requested fixed precision. -/
def implementNative (H : Synthesis M (native S).readAt) :
    PrecisionInverter.Implementation M f S.pooled := by
  rw [← native_law S,Instruments.pooled_law]
  exact H.implementation

end Native

end
end OwfCommit.PooledInverterInstrument
