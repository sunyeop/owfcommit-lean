import V19ResponderProofMix
import V19TargetProofTransport
import V19OutputProofMap

/-! Attach the shift, rejection, projection, and fair selector to a two-stage measured sampler. -/
namespace OwfCommit.V19ResponderProofEndpoint

open Filter NativeTargetHash
open V19PublicKey (Index)
open V19FairTapeMachine (Code append WidthCode)
open V19UniformInverter (backend)
open V19LengthProofRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open V19ResponderProofLaw V19ResponderProofTrial V19ResponderProofWidth
open V19ResponderProofMix V19ResponderProofCompute
open V19UniformCollisionBackend (Attack index)
open V19TargetProofTransport (after Routine)

variable {F : Family} {I : Index F} {T : Type} {compile : T → Attack F} {A : T}

theorem ofRuns (C : V19IndexedWireHash.Code I)
    (h : Runs I (compile A) (assign I)) : Samplable (index I compile) A := by
  intro k
  obtain ⟨P,ok⟩ := h k
  obtain ⟨Q,mapQ⟩ := after (@V19OutputProofMap.map) P (suppliedCode C) (pairCode C)
    C.inputWidth (finish I) (candidate C)
  obtain ⟨R,runR⟩ := V19ResponderProofGuard.guard (valid C) Q
  apply combine (compile := compile) (A := A) C k R
  filter_upwards [ok] with n H u test
  rw [runR,mapQ,trial]
  cases active I n u with
  | false =>
    exact le_add_of_nonneg_right (by unfold inversePower; positivity)
  | true =>
    simp only [ite_true,PMF.map_comp]
    exact H u (test ∘ Option.map (finish I n u))

/-- A uniform backend for two stages with a classical public challenge
suffices for every fixed target. No hypothesis refers to the hash response. -/
theorem ofUniform (C : V19IndexedWireHash.Code I)
    (H : ∀ {w : ℕ → ℕ}, WidthCode w → ∀ f : Feed I w,
      Routine (a := w) (b := F.width) (v := input I) f → Runs I (compile A) f) :
    Samplable (index I compile) A :=
  ofRuns (compile := compile) (A := A) C
    (H (suppliedCode C) (assign I) (challenge C))

end
end OwfCommit.V19ResponderProofEndpoint

