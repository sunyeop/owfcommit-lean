import OwfCommit.Circuits.Interactions.ReachBoundCore
import OwfCommit.Protocol.Construction.Endpoint

/-!
# Request coverage for the public protocol

The sender's length guard and the opening implementation are both
derived from the normalized construction. They are independent of the
verifier network and require no additional assumptions on its replies.
-/
namespace OwfCommit.CircuitModel.NandVerifier

open WordAlgorithmGrowth (Poly)
open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (code)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2600
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family

theorem cover {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (B : Network) :
    ∃ c k U, Poly id U ∧ Covers ⟨B,c,k⟩ (ProtocolConstructionEndpoint.protocol hf) U := by
  obtain ⟨U,p,guard⟩ :=
    RoundScheduleTraffic.guard (normalized hf).secure (code hf) (normalized hf).code
  have E := HonestImplementationEndpoint.machine (normalized hf).secure (code hf) (normalized hf).code
  obtain ⟨c,k,ok⟩ := cover_of_protocol E B p guard
  exact ⟨c,k,U,p,ok⟩

end
end OwfCommit.CircuitModel.NandVerifier
