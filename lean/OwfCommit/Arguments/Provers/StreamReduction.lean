import OwfCommit.Arguments.Provers.StreamGraphScore
import OwfCommit.Arguments.Provers.PrecisionSoundness
import OwfCommit.Arguments.Provers.ResponseLeaf
import OwfCommit.Model.PhysicalSender

/-! The accuracy required of a registered soundness reduction can be
checked against the expected, history-local opening scores of the stream. -/
namespace OwfCommit.NPStreamReduction
open ArgumentReduction ProverInstruments ProverResponseLaw NativeSenderOpening Filter
open PublicModelAsymptotic NPStreamGraphScore
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open private OwfCommit.NPNativeCompiler.rounds_pos from OwfCommit.Arguments.Provers.NativeCompiler
open private OwfCommit.PhysicalSender.dimension_pos from OwfCommit.Model.PhysicalSender
open private OwfCommit.NPLiveDensity.live from OwfCommit.Arguments.Provers.LiveDensity

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R)
  (gens : U.Program → ℕ → NPGenerator.Generator R)
  (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C * (n+1)^k)
  (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

local notation "P" => PublicTheorem.protocol key f
local notation "V" => ExchangeGrammar.rule key f
local notation "baseWire" => StoppedSecurity.padded key f
local notation "live" => UniformPublicStop.live key f
local notation "canonical" => NPNativeCompiler.attacker (base := baseWire) D V U gens lengths
local notation "count" => NPGenerator.slots U gens D lengths
local notation "I" => NPGenerator.install U gens

/-- Read the native leaf test on the surviving register. The prechallenge
map and the opening labels are determined by the public row and control. -/
def measuredScore (A : U.Program) (n : ℕ) {m : ℕ} (e : Fin m) (b : Bool) :
    Option (Prepared ((I).machines.Memory A n) P n) → ℝ
  | some (.live x G j t ⟨_,c,σ⟩) =>
    OpeningMixture.score (NPResponseLeaf.liveTest (I) A P n x G j t
      (OwfCommit.PhysicalSender.dimension_pos σ) c e σ) P n b
  | _ => 0

theorem measuredScore_eq (A : U.Program) (n : ℕ) {m : ℕ} (e : Fin m) (b : Bool)
    (o : Option (Prepared ((I).machines.Memory A n) P n)) :
    measuredScore U gens key f A n e b o = localScore (base := baseWire) U A n V gens e b o := by
  rcases o with _ | q
  · rfl
  cases q with
  | «live» x G j t mem =>
    obtain ⟨d,c,σ⟩ := mem
    exact NPResponseLeaf.liveTest_score I A P n x G j t
      (OwfCommit.PhysicalSender.dimension_pos σ) c σ e b σ
  | _ => rfl

def expectedGap (A : U.Program) (n : ℕ) : ℝ :=
  ((count A n : ℕ) : ℝ)⁻¹ * ∑ e : Fin (count A n),
    scoreMean (NPStreamWire.selected U D A P n V gens e.val)
      (fun o => measuredScore U gens key f A n e false o - measuredScore U gens key f A n e true o)

/-- The original graph attack and the local evaluation on the measured
execution have the same signed gap at every security parameter. -/
theorem canonical_eq (A : U.Program) (n : ℕ) :
    (test (canonical A n) P n (live P n)).signedGap P n = expectedGap D U gens lengths key f A n := by
  let idx := beforeIndex I D A P n (gens A n).finite
  let cap : NPResponseRegisters.Capacity idx (count A n) :=
    fun i => NPGenerator.slots_cover_edges U gens D lengths P A n (idx i).property
  let pos := NPGenerator.slots_pos U gens D lengths A n
  have rounds := OwfCommit.NPNativeCompiler.rounds_pos key f n
  rw [UniformPublicStop.stopping,NPNativeCompiler.attacker_gap (base := baseWire) D V U gens lengths A n rounds]
  rw [expectedGap]
  simp_rw [measuredScore_eq]
  exact signedGap_eq U D A n V gens idx (count A n) cap pos rounds

variable (J : Interpreter)

/-- Registering code at each fixed precision suffices. The comparison
uses the compact experiment and the actual interpreter advantage. -/
def realization (program : U.Program → ℕ → J.Program)
    (score : ∀ A t, ∀ᶠ n in atTop, |expectedGap D U gens lengths key f A n| ≤
      |(test (J.circuit P (program A t) n) P n (live P n)).signedGap P n| + inversePower n t) :
    NPPrecisionSoundness.Realization D U gens lengths J key f := by
  refine ⟨program,?_⟩
  intro A t
  filter_upwards [score A t] with n h
  rw [canonical_eq D U gens lengths key f A n]
  exact h

end
end OwfCommit.NPStreamReduction
