import OwfCommit.Arguments.Verifiers.ActiveVerifier
import OwfCommit.Trees.HonestReplyWidth
import OwfCommit.Protocol.Traffic.TrafficArgument

/-!
The receiver follows the protocol's public stopping rule, including the triangular rows,
key exchange and branch acknowledgements.
-/
namespace OwfCommit.ActiveVerifierPublic

open ArgumentReduction ClassicalInteraction SimulatorCost VerifiedSimulation
open ActiveVerifier PublicHashKey

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "P" => PublicTheorem.protocol I.wire f
local notation "width" => HonestReplyWidth.bound I.wire d
local notation "codec" => TrafficCalendar.codec I.wire f
local notation "incoming" => TrafficArgument.incoming I f

/-- Every recorded commitment uses the actual receiver replies and opens
successfully under the public-abort rule. -/
theorem recorded_opens (n : ℕ) (b : Bool) (s : Bits ((P).senderCoins n)) :
    let t := transcript (trace P n (width n) b s ((P).rounds n) [])
    (P).verify n t b ((P).openBit n b s t) = true := by
  dsimp only
  rw [transcript_eq P _ _ _ _ (fun t m => HonestReplyWidth.reply_length I.wire f n _ t m)]
  exact PublicTheorem.perfectlyCorrect I.wire f n b s (fun _ => false)

def programs : TrafficArgument.Verifiers := CompactVerifier.Programs.ofWire codec incoming (native width)

def registration : MeasuredSimulator.Registration ((programs I f).toWire codec incoming) P := by
  rw [programs,CompactVerifier.Programs.toWire_ofWire]
  exact ActiveVerifier.registration width P

theorem compact_simulation {B : SenderSemantics} {J R} (D : WitnessPreservingReduction J R)
    (hide : StatisticallyHiding B.execution P) :
    SourceSimulator.SecureWith (R := R) (TrafficArgument.views I f D (programs I f)
      (registration I f).rounds) P id :=
  CompactVerifier.approxSecureWith codec incoming (programs I f) (B := B) D
    (registration I f).dilation (registration I f).rounds hide (registration I f).guarantee

theorem simulator_polynomial {J R} (D : WitnessPreservingReduction J R) :
    SourceSimulator.Polynomial id (SourceSimulator.registerClock D (registration I f).clock).time :=
  (registration I f).sourceClock_polynomial D

end
end OwfCommit.ActiveVerifierPublic
