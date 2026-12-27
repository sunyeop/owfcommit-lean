import OwfCommit.Arguments.Provers.Generator
import OwfCommit.Arguments.Provers.ResponseRegisters
import OwfCommit.Arguments.Provers.OpeningAttack

/-! Fix the complete graph test from the output of the measured generator
and the two response circuits. Only the preparations on verified pairs
and their common implementation are needed from the opening attacker. -/
namespace OwfCommit.NPCompiledRound
open ClassicalInteraction ArgumentReduction ProverInstruments NativeSenderOpening
open NPGenerator ProverResponseLaw Filter
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R) (P : BitProtocol) (U : Family R)
  (gens : U.Program → ℕ → Generator R)
  (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)

local notation "family" => NPGenerator.install U gens

def opening (A : U.Program) (n : ℕ) := NPResponseRegisters.openingCircuit
  (beforeIndex family D A P n (gens A n).finite) (slots U gens D width A n)
  (slots_pos U gens D width A n) (fun i => slots_cover_edges U gens D width P A n ((beforeIndex family D A P n (gens A n).finite i).property))

variable (J : Interpreter) (live : BitProtocol → ℕ → Transcript → Bool)
local notation "testAt" => fun (A : U.Program) (n : ℕ) => (opening D P U gens width A n).val.test

/-- Commit and finish gates on a single sender. The only state comparison
is before the challenge and on entries whose openings verify. -/
structure Gates where
  commit : U.Program → ℕ → Circuit
  finish : ∀ A n, Transcript → (commit A n).Control →
    NPOpeningAttack.Preparation (commit A n).memory ((testAt) A n).dim
  entries : ∀ A, ∀ᶠ n in atTop, let S := (testAt) A n
    let guarded := NPOpeningAttack.restrictToTranscript (commit A n) S (finish A n)
    ∀ i j, P.verify n (S.transcript i) (S.bit i) (S.witness i) = true →
      P.verify n (S.transcript j) (S.bit j) (S.witness j) = true →
      S.state i j = NPOpeningAttack.preparedDensity (commit A n) S guarded P n (live P n) i j
  program : U.Program → J.Program
  compiled : ∀ A, ∀ᶠ n in atTop, let S := (testAt) A n
    J.circuit P (program A) n = NPOpeningAttack.install (commit A n) S
      (NPOpeningAttack.restrictToTranscript (commit A n) S (finish A n))

variable {D P U gens width J live}

def Gates.implementation (G : Gates D P U gens width J live) :
    NPOpeningAttack.NativeImplementation D family P J live where
  slots := slots U gens D width
  polynomial := slots_eventually_polynomial U gens D width
  finite A n := (gens A n).finite
  length := opening D P U gens width
  commit := G.commit
  finish A n := NPOpeningAttack.restrictToTranscript (G.commit A n) ((testAt) A n) (G.finish A n)
  calibrated A := (G.entries A).mono (fun n eq => ⟨NPOpeningAttack.Calibration.ofRestrictedDensity
    (G.commit A n) ((testAt) A n) (G.finish A n) P n (live P n) eq⟩)
  attacker := G.program
  synthesized := G.compiled

theorem Gates.sound (G : Gates D P U gens width J live) (efficient : BitProtocol → Prop)
    (correct : PerfectlyCorrect P) (binding : CollapseBinding (J.semantics efficient live).execution P) (A : U.Program) :
    Negligible (fun n => ((family).machines.falseRuns WireSoundness.verifier).experiment D P A n true) :=
  G.implementation.sound efficient correct binding A

end
end OwfCommit.NPCompiledRound
