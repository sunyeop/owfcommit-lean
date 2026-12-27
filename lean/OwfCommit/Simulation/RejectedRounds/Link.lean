import OwfCommit.Simulation.RejectedRounds.Columns

/-! Compile the supported core and the exact fallback to one program for every size. Pass the resulting comparison to the measured simulator. -/
namespace OwfCommit.RejectedRoundLink

open Matrix ClassicalInteraction GuessCircuitCost VerifiedSimulation VerifierSimulation
open AdaptiveVerifierProgram (Program)
open RejectedRoundSession (Supported)
open VerifierScopeWitness (physical preserves)
open RejectedRoundCode (Ready Core program valid emit)
open LocalSimulation (pathOverlap)
open MatchedColumnSimulator (Columns)
open MatchedKrausError (columns)
open KrausEquality RewindCircuit
open scoped Matrix.Norms.L2Operator ENNReal
open RejectedRoundColumns (Accurate Correct complete)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F) (f : FunctionFamily d)

abbrev Source := ∀ A : Program, Core A

local notation "wire" => (InputSizedVerifier.compactPrograms I f).toWire
  (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)
local notation "P" => PublicTheorem.protocol I.wire f

variable (C : Source)

def forward : RewindCompilerEndpoint.Forward wire where
  machine A := (emit (C A)).choose
  program A := program (C A)
  raw A := (emit (C A)).choose_spec
  valid A := valid (C A)

def generated : MeasuredSimulator.Generated wire :=
  RewindCompilerEndpoint.generated (forward I f C)

theorem accurate (ok : ∀ A, Correct P (C A)) :
    MatchedColumnSimulator.Approximates P (generated I f C) := by
  intro A _ _
  refine ⟨fun n => (1/2 : ℝ)^n,fun n => by positivity,
    SequentialSoundness.half_pow_negligible_linear (rounds := id)
      (Filter.Eventually.of_forall fun _ => le_rfl),?_⟩
  intro n X _ i
  let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
  change Accurate ((wire).matchedInstrument A P J.n J.h J.graph J.d J.i)
    (program (C A) J) (valid (C A) J) ((1/2 : ℝ)^n)
  rw [InputSizedVerifier.compact_matched I f A P J]
  exact complete P (C A) (ok A) J

theorem measured (ok : ∀ A, Correct P (C A)) :
    MeasuredBranchSimulator.Measured P (generated I f C) :=
  MatchedColumnSimulator.measured_of_columns _ _ (accurate I f C ok)

end

end OwfCommit.RejectedRoundLink
