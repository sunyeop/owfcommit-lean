import V19ActiveVerifier
import V19HonestReplyWidth
import V19TrafficArgument

/-! The active receiver uses the actual stopped v19 wire protocol, including
its triangular rows, key exchange, and branch acknowledgements. -/
namespace OwfCommit.V19ActiveVerifierPublic

open ArgumentReduction ClassicalInteraction SimulatorCost VerifiedSimulation
open V19ActiveVerifier V19PublicKey

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "P" => V19PublicTheorem.protocol I.wire f
local notation "width" => V19HonestReplyWidth.bound I.wire d
local notation "codec" => V19TrafficCalendar.codec I.wire f
local notation "incoming" => V19TrafficArgument.incoming I f

/-- Every recorded commitment uses the actual receiver replies and opens
successfully under the public-abort rule. -/
theorem recorded_opens (n : ℕ) (b : Bool) (s : Bits ((P).senderCoins n)) :
    let t := transcript (trace P n (width n) b s ((P).rounds n) [])
    (P).verify n t b ((P).openBit n b s t) = true := by
  dsimp only
  rw [transcript_eq P _ _ _ _ (fun t m => V19HonestReplyWidth.reply_length I.wire f n _ t m)]
  exact V19PublicTheorem.perfectlyCorrect I.wire f n b s (fun _ => false)

def programs : V19TrafficArgument.Verifiers := V19CompactVerifier.Programs.ofWire codec incoming (native width)

def registration : V19MeasuredSimulator.Registration ((programs I f).toWire codec incoming) P := by
  rw [programs,V19CompactVerifier.Programs.toWire_ofWire]
  exact V19ActiveVerifier.registration width P

theorem compact_simulation {B : SenderSemantics} {J R} (D : WitnessPreservingReduction J R)
    (hide : StatisticallyHiding B.execution P) :
    SourceSimulator.SecureWith (R := R) (V19TrafficArgument.views I f D (programs I f)
      (registration I f).rounds) P id :=
  V19CompactVerifier.approxSecureWith codec incoming (programs I f) (B := B) D
    (registration I f).dilation (registration I f).rounds hide (registration I f).guarantee

theorem simulator_polynomial {J R} (D : WitnessPreservingReduction J R) :
    SourceSimulator.Polynomial id (SourceSimulator.registerClock D (registration I f).clock).time :=
  (registration I f).sourceClock_polynomial D

end
end OwfCommit.V19ActiveVerifierPublic
