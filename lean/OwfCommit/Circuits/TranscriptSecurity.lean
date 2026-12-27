import OwfCommit.Circuits.Security.RecordedArgument
import OwfCommit.Circuits.Ancillas.GraphCostPrefix
import OwfCommit.Circuits.Ancillas.Sender
import OwfCommit.Circuits.Ancillas.SenderCoin
import OwfCommit.Circuits.Ancillas.CoinStrict

/-!
# Commitments and arguments with temporary work qubits and a separate log

Work qubits are initialized for each call. The verifier may keep quantum
memory between calls. A recorder on a larger register retains the public
events independently of what the verifier chooses to remember.

Here the efficient recorder simulation assumes a private dimension that is a
power of two. The reference may have any finite dimension. The construction
fixes its compiler before the security parameter, witness and initial joint
state.
-/
namespace OwfCommit.TranscriptSecurity

open CanonicalCircuit (OWF)
open FrontierCircuit (Device)
open ProtocolConstructionEndpoint (protocol)
open MachineNP (IsNP)
open TranscriptBuffer (Processor)
open TranscriptCircuit (Simulator SlotsDecoder Complete)
open FreshAncilla (Realizes ofDevice)
open FreshAncilla.Coin (oldDevices boundedDevices)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3300

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

/--
Commitment security and recorded arguments with temporary work qubits. For
verifier actions at fixed private width, allowing one temporary qubit
strictly enlarges the class realizable with no temporary qubits. The
comparison requires agreement under continuations.
-/
structure Result : Prop where
  original : UniformCircuitSecurity.Result h
  binding : CollapseBinding CircuitFreshParticipant.execution (protocol h.secure)
  senders : ∀ A, CircuitFreshParticipant.Physical (protocol h.secure) A
  forward : ∀ A : FreshAncilla.Family, Realizes (protocol h.secure) A.target A
  reverse : ∀ B : Device, ∃ c k, Realizes (protocol h.secure) B (ofDevice B c k)
  strict : oldDevices ⊂ boundedDevices 1
  arguments : ∃ (U : Processor) (T : Simulator U),
    Complete (protocol h.secure) T ∧ ∀ R, IsNP R → Argument h T R

/--
Use the same circuit one-wayness assumption for senders with temporary
workspace and for NP arguments with a separately recorded transcript.
-/
theorem security_with_transcripts : Result h := by
  obtain ⟨U⟩ := TranscriptBuffer.processor
  obtain ⟨T,t⟩ := TranscriptCircuit.exists_transcript_simulator h.secure U
  obtain ⟨b,c⟩ := CircuitFreshParticipant.secure h.secure
  exact ⟨UniformCircuitSecurity.security_from_uniform_circuits h,b,c,FreshAncilla.forward _,
    FreshAncilla.reverse h.secure,FreshAncilla.Coin.strict_one,
    U,T,t,from_np h T t⟩

/--
Choose the processor and log decoder before the function family. The
simulator construction may depend on the family and is fixed before the NP
relation.
-/
theorem common_transcript_decoder :
    ∃ (U : Processor) (L : SlotsDecoder U),
      ∀ (w : ℕ → ℕ) (g : FunctionFamily w) (a : OWF g),
        ∃ T : Simulator U, T.reader = L ∧ Complete (protocol a.secure) T ∧
          ∀ R, IsNP R → Argument a T R := by
  obtain ⟨U,L,c⟩ := TranscriptCircuit.one_reader
  refine ⟨U,L,fun w g a => ?_⟩
  obtain ⟨T,e,t⟩ := c w g a.secure
  exact ⟨T,e,t,from_np a T t⟩

/--
Use hardness for arbitrary polynomial-time candidate-circuit printers. An
invalid description contributes zero success probability.
-/
theorem of_printers (evaluation : CanonicalCircuit.Evaluated f)
    (hard : CanonicalCircuit.PrintedHard f) : ∃ a : OWF f, Result a := by
  obtain ⟨a,_⟩ := UniformCircuitSecurity.of_printers evaluation hard
  exact ⟨a,security_with_transcripts a⟩

/--
Derive a protocol with recorded verifier views from existence in the
machine model, allowing a change of output representation.
-/
theorem of_existence
    (old : ∃ (w : ℕ → ℕ) (g : FunctionFamily w),
      IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend w) g) :
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w) (a : OWF g), Result a := by
  obtain ⟨w,g,a⟩ := CanonicalCircuit.existence_iff.mp old
  exact ⟨w,g,a,security_with_transcripts a⟩

end
end OwfCommit.TranscriptSecurity
