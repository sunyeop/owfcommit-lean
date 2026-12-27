import OwfCommit.Circuits.Consequences
import OwfCommit.Circuits.Printing.Complete
import OwfCommit.Circuits.Printing.False
import OwfCommit.Circuits.Printing.Equivalent

/-!
# Uniform circuit generation for adaptive calls and transcript simulation

For each call family the gate list depends only on input length. Classical
data enter on basis wires, and private quantum inputs may be correlated with
an untouched reference. The simulator also uses a length-uniform circuit. Its
cost includes classical decoding of the measured record.
-/
namespace OwfCommit.PrintedCircuitSecurity

open ArgumentReduction
open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)
open MachineNP (IsNP)
open TranscriptBuffer (Processor)
open TranscriptCircuit (Simulator SlotsDecoder)
open PrivateDimension (Selector selector)
open PrintedCircuit (Writer Printed)
open PrintedCircuit.Static (Family Law ByLength Dynamic Realizes Implements Reverse)
open PrintedCircuit.Static.Initial (FalseOnly)
open UniformDirectedCompiler (Compiler)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
set_option maxRecDepth 3000

/--
Translate between input-dependent programs and length-uniform families,
preserving the operators for each observation. For a statement source the
translation also preserves and reflects support on false statements.
-/
structure Circuits : Prop where
  compile : ∀ W : Writer, ∃ F, Implements W F
  reverse : ∀ F : Family, F.Uniform → ∃ W, Reverse F W
  channels : ∀ {p : Message → ℕ} (T : Law p), Dynamic T ↔ ByLength T
  verifier : ∀ V : FreshAncilla.Family, ∃ F,
    Realizes AdaptiveVerifier.size AdaptiveVerifier.input V.program F
  participant : ∀ B : CircuitFreshParticipant.Family, ∃ F,
    Realizes AdaptiveSender.Input.n AdaptiveSender.input
      (fun x : B.Domain => B.program x.n x.w) F
  source : ∀ B : CircuitFreshSource.Source, ∃ F,
    Realizes id CircuitAdaptiveSource.request B.operations F ∧
    ∀ R, B.FalseOnly R ↔ FalseOnly R F B.data B.work B.records B.out

/--
Construct the uniform circuit translations independently of any
one-wayness assumption, protocol or NP relation.
-/
theorem uniform_circuit_translations : Circuits := by
  refine ⟨PrintedCircuit.Static.compile,PrintedCircuit.Static.reverse,
    fun {_} => PrintedCircuit.Static.dynamic_iff_by_length,
    PrintedCircuit.Static.verifier,PrintedCircuit.Static.participant,?_⟩
  intro B
  obtain ⟨F,h⟩ := PrintedCircuit.Static.source B
  exact ⟨F,h,PrintedCircuit.Static.Initial.false_iff h⟩

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

/--
The simulator construction `T` works for every private-dimension selector.
It gives a recorded argument for each NP relation and admits a
length-uniform implementation for every fixed reduction.
-/
structure Arguments {U : Processor} (T : Simulator U) : Prop where
  physical : ∀ C : Selector, PrivateDimension.Complete C (protocol h.secure) T
  native : ∀ R, IsNP R → TranscriptSecurity.Argument h T R
  fixed : ∀ {R} (D : Compiler R), Printed D T (protocol h.secure)

/--
Implement `T` by length-uniform circuits using its accuracy guarantee for
the chosen reduction. The implementation keeps the same log decoder.
-/
theorem arguments_with_printed_simulator {U : Processor} (T : Simulator U)
    (c : ∀ C, PrivateDimension.Complete C (protocol h.secure) T)
    (a : ∀ R, IsNP R → TranscriptSecurity.Argument h T R) :
    Arguments h T :=
  ⟨c,a,fun {_} D => PrintedCircuit.printed D T _
    ((c selector).accuracy D.toBinary.toReduction)⟩

/--
Security with transcript and public-length guarantees, together with the
exact circuit translations and a length-uniform simulator.
-/
structure Result : Prop where
  prior : CircuitConsequences.Result h
  families : Circuits
  arguments : ∃ (U : Processor) (T : Simulator U), Arguments h T

/--
Keep the protocol and transcript construction fixed while adding the
circuit translations and a uniformly printed implementation of the
simulator.
-/
theorem of_transcript_and_length_security (z : CircuitConsequences.Result h) : Result h := by
  obtain ⟨U,T,c,a⟩ := z.arguments
  exact ⟨z,uniform_circuit_translations,U,T,arguments_with_printed_simulator h T c a⟩

/--
Circuit one-wayness yields a single protocol and a simulator construction
that can be implemented by length-uniform circuits for each NP reduction.
-/
theorem security_by_input_length : Result h := of_transcript_and_length_security h (CircuitConsequences.security_with_transcripts_and_lengths h)

/--
The transcript processor and decoder can be fixed independently of both
the one-way family and the NP relation.
-/
theorem common_transcript_decoder :
    ∃ (U : Processor) (L : SlotsDecoder U),
      ∀ (w : ℕ → ℕ) (g : FunctionFamily w) (a : OWF g),
        ∃ T : Simulator U, T.reader = L ∧ Arguments a T := by
  obtain ⟨U,L,chooseT⟩ := TranscriptSecurity.common_transcript_decoder
  refine ⟨U,L,fun w g a => ?_⟩
  obtain ⟨T,e,c,z⟩ := chooseT w g a
  exact ⟨T,e,arguments_with_printed_simulator a T (fun C => PrivateDimension.complete C c) z⟩

/--
Pass from machine one-wayness to a length-uniform simulator while
preserving the function family and the constructed protocol.
-/
theorem of_machine (M : UniformWordMachine.Machine)
    (computes : ∀ n x, StackProgramCompose.Outputs M n (UniformInverter.inputWord n x)
      (List.ofFn (f n x)))
    (hard : ∀ B : FairTapeMachine.Code UniformInverter.backend d,
      Negligible (inversionProbability f B.run)) :
    ∃ a : OWF f, Result a ∧ protocol a.secure =
      protocol (Theorems.owf_of_total_evaluator M computes hard) := by
  obtain ⟨a,z,e⟩ := CircuitConsequences.of_machine M computes hard
  exact ⟨a,of_transcript_and_length_security a z,e⟩

/--
Use hardness for arbitrary polynomial-time printers of flagged circuits,
with malformed descriptions counted as failures.
-/
theorem of_flagged_printers (evaluation : CanonicalCircuit.Evaluated f)
    (hard : FlaggedInverter.Printed.Hard f) : ∃ a : OWF f, Result a := by
  obtain ⟨a,z⟩ := CircuitConsequences.of_flagged_printers evaluation hard
  exact ⟨a,of_transcript_and_length_security a z⟩

end
end OwfCommit.PrintedCircuitSecurity
