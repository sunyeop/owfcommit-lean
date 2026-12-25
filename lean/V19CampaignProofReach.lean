import V19CampaignProofTracks
import V19RecordProofRoutines

/-! Only the actually available output codes are needed in either retained bank. -/
namespace OwfCommit.V19CampaignProofReach

open Matrix ClassicalInteraction V19RetainedWorkspace V19HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening V19HeavyWorkspaceSender V19MotionProof
open V19FlowProofPlan V19ResponderProofLink V19RecordProofRetain
open V19PublicKey V19RecordProofSetup V19HeavyParentInstrument
open V19RecordProofNative (slice)
open V19CampaignProofSupport (Output)
open V19ResponderProofSubset (Tracks)
open V19CampaignProofTracks (Congruent)
open private OwfCommit.V19HeavyHistoryWorkspace.onData_one from V19HeavyHistoryWorkspace
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 3000
set_option maxHeartbeats 1600000

theorem restricts_congruent {X : Type} [Fintype X] {d D : ℕ}
    (J : Instrument X d) (slots r used : ℕ) (enc : Operator D →ₗ[ℂ] Operator d) :
    Congruent (relation J slots r used enc) := by
  intro A B M F yes no agree s t hs ht i j
  refine Eq.trans (agree _ _ ?_) (yes s t hs ht i j)
  simpa only [ite_true,map_zero,Matrix.zero_apply,ite_self] using no t t ht ht j j

theorem slice_one {d D : ℕ} (e : Fin d ↪ Fin D) : slice e 1 = 1 := by
  ext i j
  change (1 : Operator D) (e i) (e j) = (1 : Operator d) i j
  simp [Matrix.one_apply,e.injective.eq_iff]

theorem restriction_one {X : Type} [Fintype X] {d D : ℕ}
    (J : Instrument X d) (W r u : ℕ)
    (enc : Operator D →ₗ[ℂ] Operator d) (unital : enc 1 = 1) :
    relation J W r u enc 1 1 := by
  unfold relation
  rw [unital]
  exact restrict_one

theorem unital {X : Type} [Fintype X] {d D : ℕ}
    (J : Instrument X d) (W r : ℕ) (e : Fin d ↪ Fin D) :
    ((onData J W r).comp (slice e)) 1 = 1 := by
  rw [LinearMap.comp_apply,slice_one,OwfCommit.V19HeavyHistoryWorkspace.onData_one]

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  {D k t : ℕ} (e : Fin G.circuit.memory ↪ Fin D)

theorem one (j : ℕ) : rel G b (slice e) j 1 1 :=
  restriction_one _ _ _ _ (V19RecordProofSetup.inner G (slice e)) (unital _ _ _ e)

theorem tracks (j₀ j₁ : ℕ) {X : Type} {P : Plan (Option X) D k}
    {W : Program (Option X) (installed G b).circuit.memory}
    (live : Live (rel G b (slice e) j₀) (rel G b (slice e) j₁) id P t W) :
    Tracks (rel G b (slice e) j₀) (rel G b (slice e) j₁) id
      (fun x => Output P t (some x)) P t W :=
  V19CampaignProofTracks.tracks live
    (restricts_congruent _ _ _ _ (V19RecordProofSetup.inner G (slice e)))
    (V19RecordProofSetup.zero G b (slice e) j₁) (one G b e j₁)

end

end OwfCommit.V19CampaignProofReach
