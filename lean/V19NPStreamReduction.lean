import V19NPStreamGraphScore
import V19NPPrecisionSoundness
import V19NPResponseLeaf
import V19PhysicalSender

/-! The accuracy required of a registered soundness reduction can be
checked against the expected, history-local opening scores of the stream. -/
namespace OwfCommit.V19NPStreamReduction
open ArgumentReduction ProverInstruments ProverResponseLaw NativeSenderOpening Filter
open V19PublicModelAsymptotic V19NPStreamGraphScore
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open private OwfCommit.V19NPNativeCompiler.rounds_pos from V19NPNativeCompiler
open private OwfCommit.V19PhysicalSender.dimension_pos from V19PhysicalSender
open private OwfCommit.V19NPLiveDensity.live from V19NPLiveDensity

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C * (n+1)^k)
  (key : V19Grid.KeyWire F) (f : FunctionFamily d)

local notation "P" => V19PublicTheorem.protocol key f
local notation "V" => V19Abort.rule key f
local notation "baseWire" => V19StoppedSecurity.padded key f
local notation "live" => V19UniformPublicStop.live key f
local notation "canonical" => V19NPNativeCompiler.attacker (base := baseWire) D V U gens lengths
local notation "count" => V19NPGenerator.slots U gens D lengths
local notation "I" => V19NPGenerator.install U gens

/-- Read the native leaf test on the surviving register. The prechallenge
map and the opening labels are determined by the public row and control. -/
def measuredScore (A : U.Program) (n : ℕ) {m : ℕ} (e : Fin m) (b : Bool) :
    Option (Prepared ((I).machines.Memory A n) P n) → ℝ
  | some (.live x G j t ⟨_,c,σ⟩) =>
    OpeningMixture.score (V19NPResponseLeaf.liveTest (I) A P n x G j t
      (OwfCommit.V19PhysicalSender.dimension_pos σ) c e σ) P n b
  | _ => 0

theorem measuredScore_eq (A : U.Program) (n : ℕ) {m : ℕ} (e : Fin m) (b : Bool)
    (o : Option (Prepared ((I).machines.Memory A n) P n)) :
    measuredScore U gens key f A n e b o = localScore (base := baseWire) U A n V gens e b o := by
  rcases o with _ | q
  · rfl
  cases q with
  | «live» x G j t mem =>
    obtain ⟨d,c,σ⟩ := mem
    exact V19NPResponseLeaf.liveTest_score I A P n x G j t
      (OwfCommit.V19PhysicalSender.dimension_pos σ) c σ e b σ
  | _ => rfl

def expectedGap (A : U.Program) (n : ℕ) : ℝ :=
  ((count A n : ℕ) : ℝ)⁻¹ * ∑ e : Fin (count A n),
    scoreMean (V19NPStreamWire.selected U D A P n V gens e.val)
      (fun o => measuredScore U gens key f A n e false o - measuredScore U gens key f A n e true o)

/-- The original graph attack and the local evaluation on the measured
execution have the same signed gap at every security parameter. -/
theorem canonical_eq (A : U.Program) (n : ℕ) :
    (test (canonical A n) P n (live P n)).signedGap P n = expectedGap D U gens lengths key f A n := by
  let idx := beforeIndex I D A P n (gens A n).finite
  let cap : V19NPResponseRegisters.Capacity idx (count A n) :=
    fun i => V19NPGenerator.capacity U gens D lengths P A n (idx i).property
  let pos := V19NPGenerator.slots_pos U gens D lengths A n
  have rounds := OwfCommit.V19NPNativeCompiler.rounds_pos key f n
  rw [V19UniformPublicStop.stopping,V19NPNativeCompiler.attacker_gap (base := baseWire) D V U gens lengths A n rounds]
  rw [expectedGap]
  simp_rw [measuredScore_eq]
  exact signedGap_eq U D A n V gens idx (count A n) cap pos rounds

variable (J : Interpreter)

/-- Registering code at each fixed precision suffices. The comparison
uses the compact experiment and the actual interpreter advantage. -/
def realization (program : U.Program → ℕ → J.Program)
    (score : ∀ A t, ∀ᶠ n in atTop, |expectedGap D U gens lengths key f A n| ≤
      |(test (J.circuit P (program A t) n) P n (live P n)).signedGap P n| + inversePower n t) :
    V19NPPrecisionSoundness.Realization D U gens lengths J key f := by
  refine ⟨program,?_⟩
  intro A t
  filter_upwards [score A t] with n h
  rw [canonical_eq D U gens lengths key f A n]
  exact h

end
end OwfCommit.V19NPStreamReduction
