import OwfCommit.Commitment.MainTheorem
import OwfCommit.Commitment.ReceiverSimulation

/-!
# Classical transcripts and quantum receiver views

The receiver chooses instruments as a function of the public history and the next sender
message. The hiding proof lifts a classical transcript estimate to the receiver's joint
state with its reference. The sender interpretation specifies the strategies and opening
tests for collapse-binding.
-/

namespace OwfCommit

open Filter ClassicalInteraction
open scoped ENNReal

/-- The criterion for efficient honest execution, the class of uniform sender attacks and
their interpretation as opening tests at each length. -/
structure SenderSemantics where
  uniformClassicalP : BitProtocol → Prop
  Attack : Type
  openingTest : BitProtocol → Attack → ℕ → OpeningTest

/-- Combine this sender interpretation with arbitrary finite-dimensional receivers
communicating through classical messages. -/
noncomputable def SenderSemantics.execution (B : SenderSemantics) : ExecutionModel where
  uniformClassicalP := B.uniformClassicalP
  Attack := B.Attack
  openingTest := B.openingTest
  Receiver := fun _ => QuantumReceiver
  views := ClassicalInteraction.views

/-- A common classical transcript bound suffices even for a receiver with
    entangled private memory and reference. Finite exceptional lengths are
    absorbed by taking the actual worst-case distance at those lengths. -/
theorem statisticallyHiding_of_classical_transcripts (B : SenderSemantics)
    {P : BitProtocol} {ε : ℕ → ℝ≥0∞} (hε : Negligible ε)
    (h : ∀ᶠ n in atTop, ClassicalTranscriptBound P n (ε n)) :
    StatisticallyHiding B.execution P := by
  let worst (n : ℕ) := ⨆ R : QuantumReceiver, (views P n R).traceDistance
  have hw : ∀ᶠ n in atTop, worst n ≤ ε n :=
    h.mono fun n hn => iSup_le (quantumView_le_of_classical P n hn)
  exact ⟨worst, negligible_of_eventual_upper_bound hε hw,
    fun n R => le_iSup (fun R : QuantumReceiver => (views P n R).traceDistance) R⟩

/-- Combine the construction and binding estimates with a bound on classical transcripts for
each admissible choice of tree thresholds. -/
structure ClassicalMessageBounds {d : ℕ → ℕ} (M : ComputationModel d) (B : SenderSemantics)
    (f : FunctionFamily d) (P : BitProtocol) (H : TargetHashGame)
    extends ConstructionData M B.execution f P H where
  transcriptBound : ∀ᶠ n in atTop, TreeThresholds (f n) (treeDepth n) →
    ClassicalTranscriptBound P n
      ((repeats n : ℝ≥0∞) * (4 * treeHidingError (H.width n) + maskHidingError (compression n)))

/-- Pass from the classical transcript bound to the trace-distance bound needed by the
commitment theorem. -/
noncomputable def ClassicalMessageBounds.toConstruction {d M B f P H}
    (C : ClassicalMessageBounds (d := d) M B f P H) : ConstructionBounds M B.execution f P H where
  toConstructionData := C.toConstructionData
  receiverBound := C.transcriptBound.mono fun n hn grid R =>
    quantumView_le_of_classical P n (hn grid) R

/-- Assembly for operational receiver views. The classical construction,
    the classical hiding bound, and the uniform cryptographic reductions
    remain explicit hypotheses. -/
theorem mainClaim_of_classical_message_construction {d : ℕ → ℕ} {M : ComputationModel d}
    {B : SenderSemantics}
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ C k : ℕ, ∀ n, d n ≤ C * (n + 1) ^ k) →
      ∃ (P : BitProtocol) (H : TargetHashGame), Nonempty (ClassicalMessageBounds M B f P H)) :
    MainClaim M B.execution := by
  apply mainClaim_of_construction
  intro f hc hd
  obtain ⟨P, H, ⟨C⟩⟩ := build f hc hd
  exact ⟨P, H, ⟨C.toConstruction⟩⟩

end OwfCommit
