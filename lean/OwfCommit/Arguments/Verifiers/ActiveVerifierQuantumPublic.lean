import OwfCommit.Arguments.Verifiers.ActiveVerifierPublic
import OwfCommit.Arguments.Verifiers.ActiveVerifierQuantum

/-!
Register the verifier's measured challenge on the public transcript. Statistical hiding
yields a simulator for the compact view. Its running time is polynomial in the public
input size.
-/
namespace OwfCommit.ActiveVerifierQuantumPublic

open ArgumentReduction ClassicalInteraction VerifiedSimulation PublicHashKey

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

local notation "P" => PublicTheorem.protocol I.wire f
local notation "width" => HonestReplyWidth.bound I.wire d
local notation "codec" => TrafficCalendar.codec I.wire f
local notation "incoming" => TrafficArgument.incoming I f

/-- Interpret the verifier's measured challenge and reply logic on the compact transcript. -/
def programs : TrafficArgument.Verifiers :=
  CompactVerifier.Programs.ofWire codec incoming (ActiveVerifierQuantum.native width)

/-- Recover the measured simulator implementation after converting the compact verifier back
to the full exchanges. -/
def registration : MeasuredSimulator.Registration ((programs I f).toWire codec incoming) P := by
  rw [programs,CompactVerifier.Programs.toWire_ofWire]
  exact ActiveVerifierQuantum.registration width P

/-- Statistical hiding gives a simulation bound for this verifier class after any
witness-preserving graph reduction. -/
theorem compact_simulation {B : SenderSemantics} {J R} (D : WitnessPreservingReduction J R)
    (hide : StatisticallyHiding B.execution P) :
    SourceSimulator.SecureWith (R := R) (TrafficArgument.views I f D (programs I f)
      (registration I f).rounds) P id :=
  CompactVerifier.approxSecureWith codec incoming (programs I f) (B := B) D
    (registration I f).dilation (registration I f).rounds hide (registration I f).guarantee

/-- The corresponding clock includes preparing the graph, handling the public statement
register and simulating every repeated round. -/
theorem simulator_polynomial {J R} (D : WitnessPreservingReduction J R) :
    SourceSimulator.Polynomial id (SourceSimulator.registerClock D (registration I f).clock).time :=
  (registration I f).sourceClock_polynomial D

end
end OwfCommit.ActiveVerifierQuantumPublic
