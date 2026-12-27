import OwfCommit.Transcripts.Encoding.Schedule
import OwfCommit.Circuits.Uniform.NetworkViews

/-!
# Direct logging for the adaptive NAND network

The length bound applies to the circuit's own wire instruments. It uses
the reader width of this network. No equality of final channels, no
assumption on a measured trace field and no hidden packet limit are used.
-/
namespace OwfCommit.TranscriptBuffer
open ClassicalInteraction VerifiedSimulation RelationExecution ArgumentReduction
open TranscriptBridge OutputChannel CompiledViews CompactReceiver
open CircuitModel (Network Controller verifiers)
open InputSizedVerifier (native)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open WordAlgorithmGrowth (Poly const)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 3200
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false

def networkPresentation (A : Network) : Presentation Network.programs A where
  atRound J := A.denote.retime J.size
  polynomial := CircuitModel.NandVerifier.Reach.alphabet_poly A
  wire _ _ := rfl

def controllerPresentation (A : Controller) : Presentation verifiers A where
  atRound J := A.denote.retime J.size
  polynomial := by
    apply ((A.read_poly.restrict GuessCircuitCost.Round.size).add (const _ 1)).mono
    intro J
    change (A.capacity J.size - 1 + 1)*(J.n+1)^0 ≤ A.capacity J.size + 1
    rw [pow_zero,Nat.mul_one]
    omega
  wire _ _ := rfl

variable {K R} (D : WitnessPreservingReduction K R) {P : BitProtocol}
  (E : Protocol P) {U : ℕ → ℕ}

include E in
theorem network_capacity (p : Poly id U) (guard : ∀ n, Guard P n (U n)) :
    Capacity D Network.programs P :=
  capacity_of_presentations E D networkPresentation p guard

include E in
theorem controller_capacity (p : Poly id U) (guard : ∀ n, Guard P n (U n)) :
    Capacity D verifiers P :=
  capacity_of_presentations E D controllerPresentation p guard

variable {Hs Ms : ℕ → Type} (F : ∀ n, Codec (Hs n)) (L : ∀ n, Incoming (Hs n) (Ms n))
  (S : RoundFamily native) (select : Network → Hardware)
local notation "A₀" => CompactVerifier.Programs.ofWire F L Network.programs

theorem network_buffers (H : Processor) {T : SenderSemantics}
    (hide : StatisticallyHiding T.execution P) (cap : Capacity D Network.programs P) :
    Buffers D P H F L A₀ (fun A => S (select A)) := by
  apply buffers D P H F L A₀ (fun A => S (select A)) hide
  rw [CompactVerifier.Programs.toWire_ofWire]
  exact cap

/-- The same private/reference marginal for *any* requested width,
including runs on which a small chosen buffer overflows. -/
theorem network_marginal (P : BitProtocol) (A : Network) (n : ℕ) (X : TrueSample R) (B : ℕ) :
    (withReference (discard X.privateDim (2^(B+2))) X.referenceDim).apply
      ((views D Network.programs A P n X B).state false) =
    ((Network.views D S select).views P A (select A) n X).state false :=
  marginal D Network.programs A P n X B

end
end OwfCommit.TranscriptBuffer
