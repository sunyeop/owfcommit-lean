import OwfCommit.Arguments.Provers.NativeCompiler
import OwfCommit.Binding.Reduction.PublicModelAsymptotic

/-! At each fixed precision an interpreter program can realize the
collapse-binding advantage of the canonical graph attacker. -/
namespace OwfCommit.NPPrecisionSoundness

open ArgumentReduction ProverInstruments NativeSenderOpening Filter
open PublicModelAsymptotic
open scoped ENNReal
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

open private OwfCommit.ofReal_inversePower from OwfCommit.Commitment.MainTheorem

private theorem absorb_two {n k : ℕ} (hn : 1 ≤ n) :
    2 * inversePower n (k + 1) ≤ inversePower n k := by
  let x : ℝ := ↑(n + 1)
  have hx : 2 ≤ x := by
    dsimp [x]
    exact_mod_cast (show 2 ≤ n + 1 by omega)
  have pos : 0 < x := by linarith
  change 2 * (x⁻¹) ^ (k + 1) ≤ (x⁻¹) ^ k
  rw [pow_succ, ← mul_assoc, ← div_eq_mul_inv]
  apply (div_le_iff₀ pos).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (x⁻¹) ^ k by positivity)]

private theorem negligible_gap (P : BitProtocol) (reference : ℕ → OpeningTest)
    (actual : ℕ → ℕ → OpeningTest)
    (approx : ∀ t, ∀ᶠ n in atTop,
      |(reference n).signedGap P n| ≤ |(actual t n).signedGap P n| + inversePower n t)
    (binding : ∀ t, Negligible (fun n => ENNReal.ofReal |(actual t n).signedGap P n|)) :
    Negligible (fun n => ENNReal.ofReal |(reference n).signedGap P n|) := by
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  filter_upwards [approx (k + 1), eventually_toReal_lt (binding (k + 1)) (k + 1),
    eventually_ge_atTop 1] with n close small hn
  let z := (actual (k + 1) n).signedGap P n
  have zSmall : |z| < inversePower n (k + 1) := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using small
  have bound : |(reference n).signedGap P n| < inversePower n k := by
    change |(reference n).signedGap P n| ≤ |z| + inversePower n (k + 1) at close
    linarith [absorb_two (k := k) hn]
  rw [← OwfCommit.ofReal_inversePower]
  exact (ENNReal.ofReal_lt_ofReal_iff (inverse_pos n k)).mpr bound

private theorem gap_error_of_scores (P : BitProtocol) (n : ℕ) (S T : OpeningTest) (ε : ℝ)
    (close : ∀ b : Bool, |OpeningMixture.score S P n b - OpeningMixture.score T P n b| ≤ ε) :
    |S.signedGap P n - T.signedGap P n| ≤ 2 * ε := by
  let diff (b : Bool) := OpeningMixture.score S P n b - OpeningMixture.score T P n b
  have split : S.signedGap P n - T.signedGap P n = diff false - diff true := by
    simp only [diff,OpeningTest.signedGap,OpeningMixture.score]
    ring
  rw [split]
  calc
    |diff false - diff true| ≤ |diff false| + |diff true| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (diff false) 0 (diff true)
    _ ≤ ε + ε := add_le_add (close false) (close true)
    _ = 2 * ε := (two_mul _).symm

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R)
  (gens : U.Program → ℕ → NPGenerator.Generator R)
  (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C * (n + 1) ^ k)
  (J : Interpreter) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

local notation "protocol" => PublicTheorem.protocol key f
local notation "live" => UniformPublicStop.live key f
local notation "canonical" => NPNativeCompiler.attacker (base := StoppedSecurity.padded key f)
  D (ExchangeGrammar.rule key f) U gens lengths
local notation "canonicalTest" => fun A n => NativeSenderOpening.test (canonical A n) protocol n (live protocol n)
local notation "actualTest" => fun a n => NativeSenderOpening.test (J.circuit protocol a n) protocol n (live protocol n)

/-- One actual interpreter program per fixed precision. Its absolute
advantage bounds the canonical attacker's advantage up to that error. -/
structure Realization where
  program : U.Program → ℕ → J.Program
  gap : ∀ A t, ∀ᶠ n in atTop,
    |(canonicalTest A n).signedGap protocol n| ≤
      |(actualTest (program A t) n).signedGap protocol n| + inversePower n t

/-- A program family approximating the signed gap supplies the required
advantage lower bound at the same precision. -/
def Realization.ofSignedGap (program : U.Program → ℕ → J.Program)
    (gap : ∀ A t, ∀ᶠ n in atTop,
      |(canonicalTest A n).signedGap protocol n - (actualTest (program A t) n).signedGap protocol n| ≤
        inversePower n t) : Realization D U gens lengths J key f where
  program := program
  gap A t := by
    filter_upwards [gap A t] with n err
    let y := (canonicalTest A n).signedGap protocol n
    let z := (actualTest (program A t) n).signedGap protocol n
    have triangle : |y| ≤ |y - z| + |z| := by simpa only [sub_zero] using abs_sub_le y z 0
    change |y - z| ≤ inversePower n t at err
    change |y| ≤ |z| + inversePower n t
    linarith

/-- Matching each acceptance probability is sufficient at one additional
inverse power of precision. -/
def Realization.ofAcceptance (program : U.Program → ℕ → J.Program)
    (acceptance : ∀ A t, ∀ᶠ n in atTop, ∀ measureBit : Bool,
      |OpeningMixture.score (canonicalTest A n) protocol n measureBit -
        OpeningMixture.score (actualTest (program A t) n) protocol n measureBit| ≤ inversePower n t) :
    Realization D U gens lengths J key f :=
  Realization.ofSignedGap D U gens lengths J key f (fun A t => program A (t + 1)) (by
    intro A t
    filter_upwards [acceptance A (t + 1), eventually_ge_atTop 1] with n close hn
    exact (gap_error_of_scores protocol n _ _ _ close).trans (absorb_two hn))

def Realization.ofExact (I : NPNativeCompiler.ProtocolImplementation D U gens lengths J key f) :
    Realization D U gens lengths J key f where
  program A _ := I.program A
  gap A t := by
    filter_upwards [I.compiled A] with n equals
    change J.circuit protocol (I.program A) n = canonical A n at equals
    change |(canonicalTest A n).signedGap protocol n| ≤
      |(actualTest (I.program A) n).signedGap protocol n| + inversePower n t
    have testEqual : actualTest (I.program A) n = canonicalTest A n :=
      congrArg (fun C : Circuit => NativeSenderOpening.test C protocol n (live protocol n)) equals
    rw [testEqual]
    exact le_add_of_nonneg_right (inverse_pos n t).le

private def comparison : Interpreter where
  Program := U.Program
  circuit _ := canonical

private def exactComparison : NPNativeCompiler.ProtocolImplementation D U gens lengths
    (comparison D U gens lengths key f) key f where
  program := id
  compiled _ := Eventually.of_forall fun _ => rfl

variable {D U gens lengths J key f}

/-- Binding of the interpreter's actual programs implies binding of the
canonical comparison when each fixed precision has an implementation. -/
theorem Realization.comparison_binding (I : Realization D U gens lengths J key f)
    (efficient : BitProtocol → Prop) (binding : CollapseBinding (J.semantics efficient live).execution protocol) :
    CollapseBinding ((comparison D U gens lengths key f).semantics efficient live).execution protocol := by
  intro A
  exact negligible_gap protocol (canonicalTest A) (fun t n => actualTest (I.program A t) n)
    (I.gap A) (fun t => binding (I.program A t))

/-- The native false-run bound follows from genuine binding of the
actual interpreter with arbitrary registers in its approximating programs. -/
theorem Realization.sound (I : Realization D U gens lengths J key f)
    (efficient : BitProtocol → Prop) (correct : PerfectlyCorrect protocol)
    (binding : CollapseBinding (J.semantics efficient live).execution protocol) (A : U.Program) :
    Negligible (fun n => ((NPGenerator.install U gens).machines.falseRuns
      WireSoundness.verifier).experiment D protocol A n true) :=
  (NPNativeCompiler.soundnessSender D U gens lengths (comparison D U gens lengths key f) key f
    (exactComparison D U gens lengths key f)).sound efficient correct (I.comparison_binding efficient binding) A

end
end OwfCommit.NPPrecisionSoundness
