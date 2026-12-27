import OwfCommit.Arguments.Provers.StreamReduction

/-! The graph hybrid certifies a positive-direction advantage. A compiled
sender only needs to retain that direction, and the soundness proof can
use a fixed program that retains inverse-polynomial advantage on an
infinite subsequence. -/
namespace OwfCommit.OpeningAdvantage

open ArgumentReduction ProverInstruments NativeSenderOpening Filter ChallengeSoundness
open PublicModelAsymptotic
open scoped ENNReal
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.ChallengeSoundness.telescope from OwfCommit.Arguments.Soundness.ChallengeSoundness
open private OwfCommit.NPNativeCompiler.rounds_pos from OwfCommit.Arguments.Provers.NativeCompiler
open private OwfCommit.NPPrecisionSoundness.absorb_two
  OwfCommit.NPPrecisionSoundness.comparison OwfCommit.NPPrecisionSoundness.exactComparison
  from OwfCommit.Arguments.Provers.PrecisionSoundness
open private OwfCommit.ofReal_inversePower from OwfCommit.Commitment.MainTheorem

/-- The recorded branch covers the final measured joint mass. The sign
before taking absolute values in `EdgeExperiment.bound` is therefore fixed. -/
theorem joint_le_signed {T : Tests} {M : ℕ} {gap : ℝ} (E : EdgeExperiment T M gap) :
    T.joint ≤ 4 * M * gap := by
  have positive : (0 : ℝ) < M := by exact_mod_cast E.pos
  have eq := E.branches
  rw [OwfCommit.ChallengeSoundness.telescope,E.first,← Finset.sum_div] at eq
  field_simp at eq
  nlinarith only [eq,E.coverage,E.last_nonneg]

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R)
  (gens : U.Program → ℕ → NPGenerator.Generator R)
  (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
  (J : Interpreter) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

local notation "P" => PublicTheorem.protocol key f
local notation "live" => UniformPublicStop.live key f
local notation "canonical" => NPNativeCompiler.attacker (base := StoppedSecurity.padded key f)
  D (ExchangeGrammar.rule key f) U gens lengths
local notation "streamGap" => NPStreamReduction.expectedGap D U gens lengths key f

theorem expectedGap_nonneg (A : U.Program) (n : ℕ) : 0 ≤ streamGap A n := by
  let L := NPCompiledRound.opening D P U gens lengths A n
  obtain ⟨E⟩ := L.val.experiment
  have same : streamGap A n = L.val.test.signedGap P n := by
    rw [← NPStreamReduction.canonical_eq D U gens lengths key f A n,UniformPublicStop.stopping]
    exact NPNativeCompiler.attacker_gap D (ExchangeGrammar.rule key f) U gens lengths A n
      (OwfCommit.NPNativeCompiler.rounds_pos key f n)
  have lower := joint_le_signed E
  have joint_nonneg : 0 ≤ L.val.round.tests.joint := sq_nonneg _
  have slots : (0 : ℝ) < NPGenerator.slots U gens D lengths A n := by exact_mod_cast E.pos
  rw [same]
  by_contra! negative
  exact (not_lt_of_ge (joint_nonneg.trans lower)) (mul_neg_of_pos_of_neg (by positivity) negative)

/-- This is the signed advantage of the actual registered sender talking
to the stopped public receiver. -/
def actualGap (u : J.Program) (n : ℕ) : ℝ :=
  (test (J.circuit P u n) P n (live P n)).signedGap P n

/-- A single uniform code at each accuracy can increase the desired gap.
The comparison allows arbitrary changes to both individual scores. -/
def Implements : Prop := ∀ A t, ∃ u : J.Program, ∀ᶠ n in atTop,
  streamGap A n ≤ actualGap J key f u n + inversePower n t

namespace Implements

def realization (h : Implements D U gens lengths J key f) :
    NPPrecisionSoundness.Realization D U gens lengths J key f := by
  apply NPStreamReduction.realization D U gens lengths key f J (fun A t => Classical.choose (h A t))
  intro A t
  filter_upwards [Classical.choose_spec (h A t)] with n compare
  rw [abs_of_nonneg (expectedGap_nonneg D U gens lengths key f A n)]
  exact compare.trans (add_le_add (le_abs_self (actualGap J key f (Classical.choose (h A t)) n)) le_rfl)

theorem sound (h : Implements D U gens lengths J key f) (efficient : BitProtocol → Prop)
    (correct : PerfectlyCorrect P) (binding : CollapseBinding (J.semantics efficient live).execution P)
    (A : U.Program) : Negligible (fun n => ((NPGenerator.install U gens).machines.falseRuns
      WireSoundness.verifier).experiment D P A n true) :=
  (h.realization D U gens lengths J key f).sound efficient correct binding A

end Implements

/-- Positive advantage may suffer any fixed polynomial loss, and the
comparison only applies at lengths at which the stream gap is large. -/
def Thresholds : Prop := ∀ A t, ∃ (u : J.Program) (k : ℕ), ∀ᶠ n in atTop,
  inversePower n t ≤ streamGap A n → inversePower n k ≤ actualGap J key f u n

/-- It is also sufficient for the compiler to retain the advantage on an
infinite subsequence of lengths witnessing a large reference gap. -/
def FrequentlyTransfers : Prop := ∀ A t,
  (∃ᶠ n in atTop, inversePower n t ≤ streamGap A n) →
  ∃ (u : J.Program) (k : ℕ), ∃ᶠ n in atTop,
    inversePower n t ≤ streamGap A n ∧ inversePower n k ≤ actualGap J key f u n

theorem Implements.thresholds (h : Implements D U gens lengths J key f) :
    Thresholds D U gens lengths J key f := by
  intro A t
  obtain ⟨u,lower⟩ := h A (t+1)
  refine ⟨u,t+1,?_⟩
  filter_upwards [lower,eventually_ge_atTop 1] with n compare positive large
  linarith only [compare,large,OwfCommit.NPPrecisionSoundness.absorb_two (k := t) positive]

theorem Thresholds.frequentlyTransfers (h : Thresholds D U gens lengths J key f) :
    FrequentlyTransfers D U gens lengths J key f := by
  intro A t large
  obtain ⟨u,k,compare⟩ := h A t
  exact ⟨u,k,(large.and_eventually compare).mono (fun _ h => ⟨h.1,h.2 h.1⟩)⟩

theorem FrequentlyTransfers.negligible (h : FrequentlyTransfers D U gens lengths J key f)
    (efficient : BitProtocol → Prop) (binding : CollapseBinding (J.semantics efficient live).execution P)
    (A : U.Program) : Negligible (fun n => ENNReal.ofReal |streamGap A n|) := by
  by_contra small
  obtain ⟨t,large⟩ := not_negligible_iff_frequently_inv_pow_le.mp small
  have large' : ∃ᶠ n in atTop, inversePower n t ≤ streamGap A n := large.mono (fun n lower => by
    rw [← OwfCommit.ofReal_inversePower,abs_of_nonneg (expectedGap_nonneg D U gens lengths key f A n)] at lower
    exact (ENNReal.ofReal_le_ofReal_iff (expectedGap_nonneg D U gens lengths key f A n)).mp lower)
  obtain ⟨u,k,transferred⟩ := h A t large'
  exact Negligible.not_frequently_inv_pow_le (binding u) k (transferred.mono (fun n lower => by
    rw [← OwfCommit.ofReal_inversePower]
    exact ENNReal.ofReal_le_ofReal (lower.2.trans (le_abs_self _))))

theorem FrequentlyTransfers.sound (h : FrequentlyTransfers D U gens lengths J key f)
    (efficient : BitProtocol → Prop) (correct : PerfectlyCorrect P)
    (binding : CollapseBinding (J.semantics efficient live).execution P) (A : U.Program) :
    Negligible (fun n => ((NPGenerator.install U gens).machines.falseRuns
      WireSoundness.verifier).experiment D P A n true) := by
  let C := OwfCommit.NPPrecisionSoundness.comparison D U gens lengths key f
  have bound : CollapseBinding (C.semantics efficient live).execution P := by
    intro B
    have negligible := h.negligible D U gens lengths J key f efficient binding B
    refine negligible.congr (fun n => ?_)
    change ENNReal.ofReal |streamGap B n| = ENNReal.ofReal |(test (canonical B n) P n (live P n)).signedGap P n|
    rw [NPStreamReduction.canonical_eq]
  exact (NPNativeCompiler.soundnessSender D U gens lengths C key f
    (OwfCommit.NPPrecisionSoundness.exactComparison D U gens lengths key f)).sound efficient correct bound A

theorem sound_of_thresholds (h : Thresholds D U gens lengths J key f)
    (efficient : BitProtocol → Prop) (correct : PerfectlyCorrect P)
    (binding : CollapseBinding (J.semantics efficient live).execution P) (A : U.Program) :
    Negligible (fun n => ((NPGenerator.install U gens).machines.falseRuns
      WireSoundness.verifier).experiment D P A n true) :=
  (h.frequentlyTransfers D U gens lengths J key f).sound D U gens lengths J key f efficient correct binding A

def score (C : Circuit) (n : ℕ) (measureBit : Bool) : ℝ :=
  OpeningMixture.score (test C P n (live P n)) P n measureBit

/-- Both biases are one-sided, in the directions that benefit the
unmeasured-minus-measured score. Any source with the stream gap can be
used, including the binary opening circuit. -/
theorem ofAcceptance (source : U.Program → ℕ → Circuit)
    (sourceGap : ∀ A, ∀ᶠ n in atTop,
      score key f (source A n) n false - score key f (source A n) n true = streamGap A n)
    (acceptance : ∀ A t, ∃ u : J.Program, ∀ᶠ n in atTop,
      (score key f (source A n) n false ≤ score key f (J.circuit P u n) n false + inversePower n t) ∧
      (score key f (J.circuit P u n) n true ≤ score key f (source A n) n true + inversePower n t)) :
    Implements D U gens lengths J key f := by
  intro A t
  obtain ⟨u,measured⟩ := acceptance A (t+1)
  refine ⟨u,?_⟩
  filter_upwards [sourceGap A,measured,eventually_ge_atTop 1] with n ideal actual positive
  change streamGap A n ≤ score key f (J.circuit P u n) n false -
    score key f (J.circuit P u n) n true + inversePower n t
  linarith only [ideal,actual.1,actual.2,OwfCommit.NPPrecisionSoundness.absorb_two (k := t) positive]

end
end OwfCommit.OpeningAdvantage
