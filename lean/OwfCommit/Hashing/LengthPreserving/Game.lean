import OwfCommit.Hashing.LengthPreserving.Field

/-! Reduce length-preserving inversion to the original family with no loss and no change in the public security parameter. -/
namespace OwfCommit.LengthPreservingHashGame

open LengthPreservingHashRead (initial observe reduce)
open LengthPreservingHashField (square promote zeros recover average)
open NormalizationInput (Transform Uniform)
open LengthNormalization (Secure)
open FairTapeMachine (Code WidthCode)
open UniformInverter (backend)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d v : ℕ → ℕ}

def test (g : Transform v v) (n : ℕ) (y : Bits (v n)) : Option (Bits (v n)) → Bool
  | none => false
  | some z => decide (g n z = y)

def success (g : Transform v v) (P : Code backend v) (n : ℕ) :=
  ((PMF.uniformOfFintype (Bits (v n))).bind fun x =>
    (observe P n (v n) (g n x)).map (test g n (g n x))) true

def OneWay (g : Transform v v) : Prop := ∀ P : Code backend v, Negligible (success g P)

variable (f : FunctionFamily d) (L : ∀ n, n ≤ v n) (D : ∀ n, d n ≤ v n)

theorem compare (P : Code backend v) (A : Code backend d)
    (run : ∀ n y, A.run n y = P.run n (promote D n y)) (n : ℕ) :
    success (square f L D) P n ≤ inversionProbability f A.run n := by
  let step := fun x : Bits n => (observe P n (v n) (promote D n (f n x))).map
    (test (square f L D) n (promote D n (f n x)))
  change ((PMF.uniformOfFintype (Bits (v n))).bind (fun x => step (initial (L n) x))) true ≤ _
  rw [average,inversionProbability,PMF.bind_apply,PMF.bind_apply,tsum_fintype,tsum_fintype]
  apply Finset.sum_le_sum
  intro x _
  rw [run]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply reduce P _ (L n)
  refine ⟨rfl,?_⟩
  intro z ok
  have e : zeros (D n) (f n (initial (L n) z)) = zeros (D n) (f n x) := of_decide_eq_true ok
  exact decide_eq_true ((Function.LeftInverse.injective (recover (D n))) e)

theorem uniform (C : WidthCode v) : Uniform (promote D) := by
  intro X r n u y input N Y
  have W := WordAlgorithmWidth.invoke C input N
  have padded := HonestImplementationClassical.padding input Y W
  apply padded.output
  exact fun x => (IndexedHashCircuitValid.of_sized _ (ThresholdParameters.pad_width (D (n x)) (y x))).symm

theorem reduction (hd : PooledInverterSynthesis.Polynomial d) (C : WidthCode v)
    (P : Code backend v) : ∃ A : Code backend d, ∀ n,
      success (square f L D) P n ≤ inversionProbability f A.run n := by
  obtain ⟨A,exec⟩ := NormalizationCompose.liftCode hd (uniform D C) P
  exact ⟨A,compare f L D P A exec⟩

theorem oneWay (hf : Secure f) (C : WidthCode v) : OneWay (square f L D) := by
  intro P
  obtain ⟨A,ok⟩ := reduction f L D hf.outputLength C P
  have s : Negligible (inversionProbability f A.run) := hf.oneWay A
  exact Asymptotics.SuperpolynomialDecay.trans_eventuallyLE (Filter.Eventually.of_forall fun _ => zero_le)
    (Asymptotics.superpolynomialDecay_zero _ _) s (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall ok)

end

end OwfCommit.LengthPreservingHashGame
