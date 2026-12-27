import OwfCommit.Circuits.Interactions.ContinuationWatchRound
import OwfCommit.Circuits.Adaptive.Views

/-!
# External log preservation through the reduction

Use the actual adaptive family and its generated device. Each round
acts on the same private register and observer register. After all
rounds, remove the temporary statement register while keeping the log
and every reference coordinate. These equalities concern the real arm.
-/
namespace OwfCommit.AdaptiveVerifier.Watch

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open HamiltonianProtocol GuessCircuitCost
open FrontierCircuit (Device)
open CircuitModel (SameChannel)
open TranscriptBridge (Update observed real output lifted sourceReal sourceViews
  source_real sector Decodes predictionError)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 3100

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (A : Family) (P : BitProtocol) {m : ℕ}

/-- Install the same observer before executing either verifier. The
input may contain arbitrary correlations with the observer and reference. -/
theorem round (J : Round) (C : Cycle J.h) (δ : Update m) :
    SameChannel
      (SampledHonest.realRound (TranscriptBridge.programs programs)
        (observed programs A J.d δ) P J.n J.h J.graph C (J.d*m) J.i)
      (SampledHonest.realRound (TranscriptBridge.programs Device.programs)
        (observed Device.programs A.target J.d δ) P J.n J.h J.graph C (J.d*m) J.i) :=
  CircuitContinuation.Watch.realRound A.target_matches δ P J C

theorem repeated (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) (δ : Update m) :
    SameChannel
      (real (TranscriptBridge.programs programs) (observed programs A d δ)
        P n h G C (d*m))
      (real (TranscriptBridge.programs Device.programs)
        (observed Device.programs A.target d δ) P n h G C (d*m)) :=
  SameChannel.sequence _ _ fun i => round A P ⟨n,h,G,d,i⟩ C δ

theorem graph (n : ℕ) (Y : VerifierSimulation.TrueInput) (δ : Update m) (a : Fin m) :
    output programs A P n Y δ a = output Device.programs A.target P n Y δ a :=
  repeated A P n Y.vertices Y.graph Y.witness Y.privateDim δ
    (TranscriptBridge.attach a Y.initial)

variable (n : ℕ) (X : TrueSample R) (δ : Update m) (a : Fin m)

/-- This equality includes the log. There is no assumption that the
private state has a field predicting the recorded events. -/
theorem source :
    sourceReal D programs A P n X δ a =
    sourceReal D Device.programs A.target P n X δ a := by
  unfold sourceReal
  rw [graph A P n (lifted D programs A n X)]
  rfl

theorem joint :
    @Eq (Operator ((X.privateDim*m)*X.referenceDim))
      ((sourceViews D programs A P n X δ a).state false)
      ((sourceViews D Device.programs A.target P n X δ a).state false) := by
  rw [source_real D programs A P n X δ a,source_real D Device.programs A.target P n X δ a,
    source D A P n X δ a]

/-- Fixing the measured log value preserves the full unnormalized
operator of private memory and the untouched reference. -/
theorem measured (b : Fin m) :
    sector b b (sourceReal D programs A P n X δ a) =
    sector b b (sourceReal D Device.programs A.target P n X δ a) := by
  rw [source D A P n X δ a]

theorem decodes (label : Fin X.privateDim → Fin m) :
    Decodes label (sourceReal D programs A P n X δ a) ↔
    Decodes label (sourceReal D Device.programs A.target P n X δ a) := by
  rw [source D A P n X δ a]

theorem prediction (label : Fin X.privateDim → Fin m) :
    predictionError label (sourceReal D programs A P n X δ a) =
    predictionError label (sourceReal D Device.programs A.target P n X δ a) := by
  rw [source D A P n X δ a]

end
end OwfCommit.AdaptiveVerifier.Watch
