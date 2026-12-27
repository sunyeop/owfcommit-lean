import OwfCommit.Circuits.Transcript.Accurate

/-!
# Efficient simulation with a separately retained public transcript

The output consists of the verifier's private register and a measured record
decoded into chronological events. They may be correlated. The implementation
is chosen before the witness, reference or joint input state. Here the
statement-level guarantee assumes a private dimension that is a power of two
and allows every finite reference dimension.
-/
namespace OwfCommit.TranscriptCircuit

open ArgumentReduction
open TranscriptBuffer (Processor)
open FrontierCircuit (Device)
open CircuitSimulator (Algorithm)
open CircuitSimulatorSource (tag_decoder)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3200

/--
Correct recording, uniform generation and polynomial running time,
together with simulation for each witness-preserving reduction.
-/
structure Complete {H : Processor} (P : BitProtocol) (S : Simulator H) : Prop where
  records : ∀ A, Recorder.Correct (S.record A) A P
  generated : ∀ A, FrontierCircuit.Simulation.Generated (S.algorithm A)
  graph : GraphBound P S.circuit
  time : ∀ {K R} (D : WitnessPreservingReduction K R),
    SourceSimulator.Polynomial (id : Subject → Subject) (Simulator.time D S)
  secure : ∀ {K R} (D : WitnessPreservingReduction K R), Simulator.Secure D S P

theorem exists_recorder {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (A : Subject) :
    ∃ T : Recorder, T.Correct A (protocol hf) := by
  obtain ⟨B,c,k,h⟩ := captures A hf
  exact ⟨⟨B,c,k⟩,h⟩

theorem complete {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)
    {H : Processor} (L : SlotsDecoder H) :
    ∃ S : Simulator H, S.reader = L ∧ Complete (protocol hf) S := by
  choose recd ok using exists_recorder hf
  obtain ⟨G,_,_,_,bound⟩ := graph_certified hf
  obtain ⟨tag,eq⟩ := tag_decoder
  let S : Simulator H := ⟨recd,G,fun _ => Classical.choice (allocation_exists _ _),L,tag,eq⟩
  exact ⟨S,rfl,ok,S.generated,bound,fun D => Simulator.polynomial D S,
    fun D => Simulator.secure D S (protocol hf) ok bound⟩

/--
For the constructed protocol and a fixed transcript processor, build a
simulator that outputs the retained private system and the decoded log.
-/
theorem exists_transcript_simulator {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (H : Processor) :
    ∃ S : Simulator H, Complete (protocol hf) S := by
  obtain ⟨L⟩ := SlotsDecoder.build H
  obtain ⟨S,_,h⟩ := complete hf L
  exact ⟨S,h⟩

/--
A single transcript decoder works for all function families. The
allocation constants and graph simulator may depend on the protocol and
verifier.
-/
theorem one_reader :
    ∃ (H : Processor) (L : SlotsDecoder H),
      ∀ (d : ℕ → ℕ) (f : FunctionFamily d) (h : Secure f),
        ∃ S : Simulator H, S.reader = L ∧ Complete (protocol h) S := by
  obtain ⟨H⟩ := TranscriptBuffer.processor
  obtain ⟨L⟩ := SlotsDecoder.build H
  exact ⟨H,L,fun _ _ h => complete h L⟩

end
end OwfCommit.TranscriptCircuit
