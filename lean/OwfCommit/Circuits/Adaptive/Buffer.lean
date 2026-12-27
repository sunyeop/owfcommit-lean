import OwfCommit.Circuits.Adaptive.Log
import OwfCommit.Circuits.Adaptive.Capacity

/-! # The common finite log processor on adaptive source paths -/
namespace OwfCommit.AdaptiveVerifier

open FrontierCircuit (Device)
open TranscriptBuffer (Processor Buffers Scheduled)
open ArgumentReduction
open InputSizedVerifier (native)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 3000

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native) (q : Device → Hardware)
  {d : ℕ → ℕ} {f : FunctionFamily d} (h : LengthNormalization.Secure f)

local notation "P₀" => ProtocolConstructionEndpoint.protocol h

theorem scheduled (H : Processor) (A : Family) : Scheduled D programs A P₀ H :=
  TranscriptBuffer.schedule D programs A P₀ H (capacity D h)

theorem buffers (H : Processor) :
    Buffers D P₀ H F L (compact F L) (fun A => S (select q A)) := by
  apply TranscriptBuffer.buffers D P₀ H F L (compact F L) _
    (U := FixedExecution.sender) (FixedExecution.commitment h).2.2.1
  rw [wire]
  exact capacity D h

end
end OwfCommit.AdaptiveVerifier
