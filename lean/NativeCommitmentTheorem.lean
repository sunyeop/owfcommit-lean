import ClassicalMessageTheorem
import NativeTargetHash

namespace OwfCommit

open Filter ClassicalInteraction NativeTargetHash
open scoped ENNReal

/-- Inputs still needed from the tree protocol, the binding reduction,
    and the base target-collision-resistant hash construction. -/
structure NativeConstruction {d : ℕ → ℕ} (M : ComputationModel d) (B : SenderSemantics)
    (f : FunctionFamily d) (P : BitProtocol) (F : Family)
    extends ProtocolData M B.execution f P F.targetHashGame where
  baseReduction : ClassicalTargetReduction F M f
  transcriptBound : ∀ᶠ n in atTop, TreeThresholds (f n) (treeDepth n) →
    ClassicalTranscriptBound P n
      ((repeats n : ℝ≥0∞) * (4 * treeHidingError (F.targetHashGame.width n) +
        maskHidingError (F.width n - F.outputWidth n)))

noncomputable def NativeConstruction.toClassicalMessageBounds {d M B f P F}
    (D : NativeConstruction (d := d) M B f P F) :
    ClassicalMessageBounds M B f P F.targetHashGame where
  toConstructionData := {
    toProtocolReductionData := {
      toProtocolData := D.toProtocolData
      compression := fun n => F.width n - F.outputWidth n
      wide := Filter.Eventually.of_forall fun n => ⟨F.gap n, Nat.sub_le _ _⟩ }
    hashReduction := F.hashReduction D.baseReduction }
  transcriptBound := D.transcriptBound

/-- Keeps the protocol fixed when using the commitment in an outer protocol. -/
theorem NativeConstruction.security {d M B f P F} (D : NativeConstruction (d := d) M B f P F)
    (hf : IsPostQuantumOWF M f) : B.execution.uniformClassicalP P ∧ PerfectlyCorrect P ∧
    StatisticallyHiding B.execution P ∧ CollapseBinding B.execution P :=
  D.toClassicalMessageBounds.toConstruction.security hf

theorem mainClaim_of_native_construction {d : ℕ → ℕ} {M : ComputationModel d}
    {B : SenderSemantics}
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ C k : ℕ, ∀ n, d n ≤ C * (n + 1) ^ k) →
      ∃ (P : BitProtocol) (F : Family), Nonempty (NativeConstruction M B f P F)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨P, F, ⟨D⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨P, D.security hf⟩

end OwfCommit
