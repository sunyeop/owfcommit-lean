import OwfCommit.Circuits.PrivateRegisters.Source
import OwfCommit.Circuits.Interactions.ContinuationWatch
import OwfCommit.Circuits.Transcript.Basic

/-!
# Equalities after complete transcript decoding

The support tables for two experiments may differ. Their readouts
are compared through all finite online observers. The public simulation
only needs its own generated decoder.
-/
namespace OwfCommit.PrivateDimension

open ArgumentReduction RelationExecution ClassicalInteraction
open TranscriptCircuit (Subject)
open TranscriptBridge (Update feed Event sector attach sourceReal sourceViews source_real
  fullReal fullViews full_real logFor replay)
open AdaptiveVerifier.Watch (read)
open TranscriptBuffer (relabel relabel_apply)
open CompiledViews (withReference)
open OutputChannel
open private OwfCommit.AdaptiveVerifier.Watch.compare_tables
  from OwfCommit.Circuits.Interactions.ContinuationWatch
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000
set_option maxRecDepth 3150

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (A : Subject) (P : BitProtocol) (n : ℕ) (X : TrueSample R)
  (bad : 2^Nat.clog 2 X.privateDim ≠ X.privateDim)

local notation "L₁" => logFor A.system A.verifier P n D X
local notation "L₂" => logFor inactiveVerifier.system inactiveVerifier.verifier P n D (sample X)
local notation "σ₁" => fullReal A.system A.verifier P n D X
local notation "σ₂" => fullReal inactiveVerifier.system inactiveVerifier.verifier P n D (sample X)
local notation "v₁" => fullViews A.system A.verifier P n D X
local notation "v₂" => fullViews inactiveVerifier.system inactiveVerifier.verifier P n D (sample X)

include bad in
theorem readout {Z : Type} [AddCommMonoid Z]
    (f : List Event → JointOperator X.privateDim X.referenceDim →+ Z) :
    read L₁ σ₁ f = read L₂ (back (d := X.privateDim) (r := X.referenceDim) σ₂) f := by
  apply OwfCommit.AdaptiveVerifier.Watch.compare_tables
  intro m δ a
  refine (replay A.system A.verifier P n D X m δ a).symm.trans ?_
  rw [source D A P n X bad δ a]
  exact (congrArg (back (d := X.privateDim) (r := X.referenceDim) (m := m))
    (replay inactiveVerifier.system inactiveVerifier.verifier P n D (sample X) m δ a)).trans
      (output_replay (feed δ a ∘ (L₂).decode) σ₂).symm

private def place {d r m : ℕ} (a : Fin m) : JointOperator d r →+ JointOperator (d*m) r where
  toFun := attach a
  map_zero' := by simp [attach]
  map_add' := by intro u v; simp only [attach,Matrix.mul_add,Matrix.add_mul]

variable {m : ℕ}

private theorem relabel_compare {d r k l : ℕ} (f : Fin k → Fin m) (g : Fin l → Fin m)
    (ρ : JointOperator (d*k) r) (σ : JointOperator (1*l) (d*r))
    (T : Operator ((d*k)*r)) (V : Operator ((1*l)*(d*r)))
    (a : T = jointToOperator ρ) (b : V = jointToOperator σ)
    (h : (∑ i, attach (f i) (sector i i ρ)) =
      (∑ j, attach (g j) (sector j j (back (d := d) (m := l) (r := r) σ)))) :
    (withReference (relabel d f) r).apply T =
    (reindexChannel d m r).apply ((withReference (relabel 1 g) (d*r)).apply V) := by
  subst T
  subst V
  exact (relabel_apply f ρ).trans ((congrArg jointToOperator h).trans
    ((relabel_apply g (back σ)).symm.trans (reindex_relabel_joint g σ)))

include bad in
theorem statistic (g : List Event → Fin m) :
    (withReference (relabel X.privateDim (g ∘ (L₁).decode)) X.referenceDim).apply
        ((v₁).state false) =
      (reindexChannel X.privateDim m X.referenceDim).apply
        ((withReference (relabel 1 (g ∘ (L₂).decode)) (X.privateDim*X.referenceDim)).apply
          ((v₂).state false)) := by
  exact relabel_compare (g ∘ (L₁).decode) (g ∘ (L₂).decode) σ₁ σ₂ _ _
    (full_real A.system A.verifier P n D X) (full_real inactiveVerifier.system inactiveVerifier.verifier P n D (sample X))
    (readout D A P n X bad (fun es => place (g es)))

theorem online (δ : Update m) (a : Fin m) :
    (withReference (relabel X.privateDim (feed δ a ∘ (L₁).decode)) X.referenceDim).apply
        ((v₁).state false) =
      (sourceViews D A.system A.verifier P n X δ a).state false := by
  rw [full_real,source_real,relabel_apply]
  exact congrArg jointToOperator (replay A.system A.verifier P n D X m δ a).symm

end
end OwfCommit.PrivateDimension
