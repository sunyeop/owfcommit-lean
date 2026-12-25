import V19RejectProofColumns

/-! Compile the supported core and the exact fallback to one program for every size. Pass the resulting comparison to the measured simulator. -/
namespace OwfCommit.V19RejectProofLink

open Matrix ClassicalInteraction GuessCircuitCost VerifiedSimulation VerifierSimulation
open V19AdaptiveVerifierProgram (Program)
open V19RejectProofSession (Supported)
open V19VerifierScopeWitness (physical preserves)
open V19RejectProofCode (Ready Core program valid emit)
open V19SimProof (pathOverlap)
open V19MatchedColumnSimulator (Columns)
open V19MatchedKrausError (columns)
open KrausEquality RewindCircuit
open scoped Matrix.Norms.L2Operator ENNReal
open V19RejectProofColumns (Accurate Correct complete)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : V19PublicKey.Index F) (f : FunctionFamily d)

abbrev Source := ∀ A : Program, Core A

local notation "wire" => (V19InputSizedVerifier.compactPrograms I f).toWire
  (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)
local notation "P" => V19PublicTheorem.protocol I.wire f

variable (C : Source)

def forward : V19PhaseProofEndpoint.Forward wire where
  machine A := (emit (C A)).choose
  program A := program (C A)
  raw A := (emit (C A)).choose_spec
  valid A := valid (C A)

def generated : V19MeasuredSimulator.Generated wire :=
  V19PhaseProofEndpoint.generated (forward I f C)

theorem accurate (ok : ∀ A, Correct P (C A)) :
    V19MatchedColumnSimulator.Approximates P (generated I f C) := by
  intro A _ _
  refine ⟨fun n => (1/2 : ℝ)^n,fun n => by positivity,
    SequentialSoundness.half_pow_negligible_linear (rounds := id)
      (Filter.Eventually.of_forall fun _ => le_rfl),?_⟩
  intro n X _ i
  let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
  change Accurate ((wire).matchedInstrument A P J.n J.h J.graph J.d J.i)
    (program (C A) J) (valid (C A) J) ((1/2 : ℝ)^n)
  rw [V19InputSizedVerifier.compact_matched I f A P J]
  exact complete P (C A) (ok A) J

theorem measured (ok : ∀ A, Correct P (C A)) :
    V19MeasuredBranchSimulator.Measured P (generated I f C) :=
  V19MatchedColumnSimulator.measured_of_columns _ _ (accurate I f C ok)

end

end OwfCommit.V19RejectProofLink
