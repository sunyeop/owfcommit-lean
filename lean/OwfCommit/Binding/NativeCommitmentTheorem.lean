import OwfCommit.Model.ClassicalMessageTheorem
import OwfCommit.Hashing.NativeTargetHash

/-!
# The commitment theorem with a concrete target hash family

The compression gap follows from the hash widths. The classical transcript estimate
controls the quantum receiver view, while the reduction to a classical target game
supplies the hash security step.
-/

namespace OwfCommit

open Filter ClassicalInteraction NativeTargetHash
open scoped ENNReal

/-- A tree protocol with its binding estimates, a reduction for the target hash family and a
classical transcript bound at every sufficiently large length. -/
structure NativeConstruction {d : ℕ → ℕ} (M : ComputationModel d) (B : SenderSemantics)
    (f : FunctionFamily d) (P : BitProtocol) (F : Family)
    extends ProtocolData M B.execution f P F.targetHashGame where
  baseReduction : ClassicalTargetReduction F M f
  transcriptBound : ∀ᶠ n in atTop, TreeThresholds (f n) (treeDepth n) →
    ClassicalTranscriptBound P n
      ((repeats n : ℝ≥0∞) * (4 * treeHidingError (F.targetHashGame.width n) +
        maskHidingError (F.width n - F.outputWidth n)))

/-- Derive the compression and hash bounds for the classical-message commitment theorem. -/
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

/-- Obtain a secure commitment from a construction for each computable family of polynomial
output width. -/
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
