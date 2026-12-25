import V19StringModel
import V19ConstructProofEndpoint
import V19BootProofMachine
import V19HonestProofReceiver
import V19HonestReplyWidth

/-! Instantiation of the public receiver and verification algorithms.
The reply bound holds for arbitrary transcripts and sender messages. -/
namespace OwfCommit.V19String

open V19PadProofNormalize (Secure normalized)
open V19TargetProofEndpoint (code)
open V19ConstructProofEndpoint (protocol)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d}

theorem public_of_code {F : NativeTargetHash.Family} {I : Index F}
    (hf : Secure f) (C : Code I) (W : WidthCode d) :
    Public (V19PublicTheorem.protocol I.wire f) := by
  have calendar := V19HonestProofPrograms.build f C W
    (V19BridgeProofJobs.unary_room id) V19BootProofMachine.count
  refine ⟨calendar.total,calendar.recvCoins,?_,?_,?_,?_⟩
  · intro n
    let copies := (V19Grid.schedule I.wire f).copies
    change 0 < (if copies.normal n then copies.count n * copies.span n else 1)
    split
    · exact Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) (Nat.zero_lt_succ _)
    · decide
  · obtain ⟨key,hash,_⟩ := V19HonestProofWidth.hash_sizes C
    obtain ⟨a,k,bound⟩ := V19HonestReplyWidth.polynomial_index I key hash hf.outputLength
    exact ⟨a,k,fun n r t m => (V19HonestReplyWidth.reply_length I.wire f n r t m).trans (bound n)⟩
  · intro X r n u v h s input N T V Z
    exact V19HonestProofReceiver.reply hf C W (z := s) input N T Z V
  · intro X r n u v h b input N T B V
    exact V19HonestProofStop.verify hf C W input N T V B

theorem public_protocol (hf : Secure f) : Public (protocol hf) :=
  public_of_code (normalized hf).secure (code hf) (normalized hf).code

end OwfCommit.V19String
