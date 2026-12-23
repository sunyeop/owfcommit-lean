import V19ActiveVerifierPublic
import V19ActiveVerifierQuantum

/-! The measured quantum challenge can be registered directly with the
chronological public v19 traffic interface. -/
namespace OwfCommit.V19ActiveVerifierQuantumPublic

open ArgumentReduction ClassicalInteraction VerifiedSimulation V19PublicKey

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "P" => V19PublicTheorem.protocol I.wire f
local notation "width" => V19HonestReplyWidth.bound I.wire d
local notation "codec" => V19TrafficCalendar.codec I.wire f
local notation "incoming" => V19TrafficArgument.incoming I f

def programs : V19TrafficArgument.Verifiers :=
  V19CompactVerifier.Programs.ofWire codec incoming (V19ActiveVerifierQuantum.native width)

def registration : V19MeasuredSimulator.Registration ((programs I f).toWire codec incoming) P := by
  rw [programs,V19CompactVerifier.Programs.toWire_ofWire]
  exact V19ActiveVerifierQuantum.registration width P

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
end OwfCommit.V19ActiveVerifierQuantumPublic
