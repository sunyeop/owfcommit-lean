import OwfCommit.Circuits.TranscriptSecurity

/-! # Applications of the recorded argument and fresh-register theorem -/
namespace OwfCommit.TranscriptSecurityChecks

open ArgumentReduction ClassicalInteraction ProverInstruments Matrix
open TranscriptCircuit (capacity bankWidth largeSize smallSize slotCode slotDecode)
open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)
open FrontierCircuit (Device)
open FreshAncilla (Realizes)
open TranscriptSecurity (security_with_transcripts)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 910000
set_option maxRecDepth 3300

-- A size with no payload bits and a nontrivial increasing size sequence.
#guard capacity 0 3 9 == 0
#guard bankWidth 0 3 0 0 == 2
#guard largeSize 1 1 1 0 == 12
#guard largeSize 1 1 1 1 == 17
#guard largeSize 1 1 1 2 == 22
#guard smallSize 1 1 1 17 == 1
#guard smallSize 1 1 1 18 == 2
#guard smallSize 1 1 1 22 == 2

example (c k n : ℕ) : Function.LeftInverse (smallSize c k n) (largeSize c k n) :=
  TranscriptCircuit.smallSize_largeSize c k n

example (b : ℕ) (u : Bits (b+2)) :
    slotCode (slotDecode b u) = u :=
  TranscriptCircuit.slotCode_decode b u

example (b : ℕ) (v : TranscriptBuffer.Register b) :
    slotDecode b (slotCode v) = v :=
  TranscriptCircuit.slotCode_injective b (TranscriptCircuit.slotCode_decode b _)

section
open FreshAncilla.Coin
open CircuitDefer (selected)

example (n : ℕ) (b : Bool) {r : ℕ} (ρ : JointOperator 1 r) :
    selected (verifierFamily.target.denote.act (challenge n).round.size 1 (challenge n).encode)
      (picks b) ρ = (1/2 : ℂ) • ρ :=
  implemented_fair verifierFamily.target_matches n b ρ

example (ρ : State 1) :
    (((coin.outcomeLaw ρ).map coin.report) (label false)).toReal = 1/2 ∧
    (((coin.outcomeLaw ρ).map coin.report) (label true)).toReal = 1/2 :=
  ⟨report_probability false ρ,report_probability true ρ⟩

end

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

example : CollapseBinding CircuitFreshParticipant.execution (protocol h.secure) :=
  (security_with_transcripts h).binding

example (A : CircuitFreshParticipant.Family) :
    CircuitFreshParticipant.Physical (protocol h.secure) A :=
  (security_with_transcripts h).senders A

example (B : Device) :
    ∃ A, Realizes (protocol h.secure) B A := by
  obtain ⟨c,k,u⟩ := (security_with_transcripts h).reverse B
  exact ⟨FreshAncilla.ofDevice B c k,u⟩

example {R : Relation} (np : MachineNP.IsNP R) :
    ∃ (U : TranscriptBuffer.Processor) (T : TranscriptCircuit.Simulator U),
      TranscriptCircuit.Complete (protocol h.secure) T ∧
      TranscriptSecurity.Argument h T R ∧ RetainedView.Argument h.secure R := by
  obtain ⟨U,T,H,a⟩ := (security_with_transcripts h).arguments
  exact ⟨U,T,H,a R np,(TranscriptSecurity.argument_iff h T H R).mp (a R np)⟩

example {R : Relation} (A : CircuitFreshGraph.Prover R) :
    A.source.FalseOnly R ↔ A.target.device.denote.FalseOnly R := A.supported

example {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
    (A : CircuitFreshGraph.Prover R) (P : BitProtocol) (n k : ℕ)
    (le : k ≤ SequentialSoundness.logSquaredRounds n) :
    (A.prefixTrace D P n k le).law.map Prod.fst =
      CircuitFreshGraph.Prover.history D P A.target.strategy n k :=
  A.prefix_target D P n k le

end OwfCommit.TranscriptSecurityChecks
