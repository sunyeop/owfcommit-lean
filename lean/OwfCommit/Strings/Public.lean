import OwfCommit.Strings.Model
import OwfCommit.Protocol.Construction.Endpoint
import OwfCommit.Arguments.Initialization.Machine
import OwfCommit.Protocol.HonestImplementation.Receiver
import OwfCommit.Trees.HonestReplyWidth

/-! Instantiation of the public receiver and verification algorithms.
The reply bound holds for arbitrary transcripts and sender messages. -/
namespace OwfCommit.StringCommitment

open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (code)
open ProtocolConstructionEndpoint (protocol)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d}

theorem public_of_code {F : NativeTargetHash.Family} {I : Index F}
    (hf : Secure f) (C : Code I) (W : WidthCode d) :
    Public (PublicTheorem.protocol I.wire f) := by
  have calendar := HonestImplementationPrograms.build f C W
    (ArgumentImplementationJobs.unary_room id) ProverInitializationMachine.count
  refine ⟨calendar.total,calendar.recvCoins,?_,?_,?_,?_⟩
  · intro n
    let copies := (ProtocolGrid.schedule I.wire f).copies
    change 0 < (if copies.normal n then copies.count n * copies.span n else 1)
    split
    · exact Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) (Nat.zero_lt_succ _)
    · decide
  · obtain ⟨key,hash,_⟩ := HonestImplementationWidth.hash_sizes C
    obtain ⟨a,k,bound⟩ := HonestReplyWidth.polynomial_index I key hash hf.outputLength
    exact ⟨a,k,fun n r t m => (HonestReplyWidth.reply_length I.wire f n r t m).trans (bound n)⟩
  · intro X r n u v h s input N T V Z
    exact HonestImplementationReceiver.reply hf C W (z := s) input N T Z V
  · intro X r n u v h b input N T B V
    exact HonestImplementationStop.verify hf C W input N T V B

theorem public_protocol (hf : Secure f) : Public (protocol hf) :=
  public_of_code (normalized hf).secure (code hf) (normalized hf).code

end OwfCommit.StringCommitment
