import OwfCommit.Circuits.Ancillas.ReachPublic
import OwfCommit.Circuits.Interactions.ContinuationWatch

/-!
# Equality of decoded transcripts in both directions

Log widths depend on the particular source. Equality is asserted after
decoding and before any conditioning. Both types of real implementation
give the same unnormalized private and reference operator in each event.
-/
namespace OwfCommit.FreshAncilla.Realizes

open ArgumentReduction RelationExecution ClassicalInteraction
open FrontierCircuit (Device)
open TranscriptBridge (Event logFor fullReal sector)
open AdaptiveVerifier.Watch (read)
open private OwfCommit.AdaptiveVerifier.Watch.compare_tables
  OwfCommit.AdaptiveVerifier.Watch.restrict_law
  OwfCommit.AdaptiveVerifier.Watch.restrictTo from OwfCommit.Circuits.Interactions.ContinuationWatch
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 2700

variable {K : ReductionModel} {R : Relation} {P : BitProtocol} {A : Family} {B : Device}
  (M : Realizes P B A) (D : WitnessPreservingReduction K R)
  (n : ℕ) (X : TrueSample R) {Z : Type} [AddCommMonoid Z]
include M

local notation "L" => logFor programs A P n D X
local notation "T" => logFor Device.programs B P n D X
local notation "σ" => fullReal programs A P n D X
local notation "τ" => fullReal Device.programs B P n D X

/-- The prefix table used here is common to both sides and only for
the proof. The actual outputs may use different finite encodings. -/
theorem full_readout (f : List Event → JointOperator X.privateDim X.referenceDim →+ Z) :
    read L σ f = read T τ f := by
  refine OwfCommit.AdaptiveVerifier.Watch.compare_tables L T σ τ f ?_
  intro m δ a
  exact (TranscriptBridge.replay programs A P n D X m δ a).symm.trans
    ((M.source D n X δ a).symm.trans (TranscriptBridge.replay Device.programs B P n D X m δ a))

/-- Filter the complete decoded transcript by any predicate, even one
chosen after the experiment. This includes an exact event list, or any
combination of tests for missing replies, aborts and challenges. -/
theorem full_event (test : List Event → Prop) :
    (∑ b : Fin (L).width, if test ((L).decode b) then sector b b σ else 0) =
    (∑ b : Fin (T).width, if test ((T).decode b) then sector b b τ else 0) := by
  exact (OwfCommit.AdaptiveVerifier.Watch.restrict_law L σ test).trans
    ((M.full_readout D n X (OwfCommit.AdaptiveVerifier.Watch.restrictTo _ _ test)).trans (OwfCommit.AdaptiveVerifier.Watch.restrict_law T τ test).symm)

end
end OwfCommit.FreshAncilla.Realizes
