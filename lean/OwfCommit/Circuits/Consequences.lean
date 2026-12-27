import OwfCommit.Circuits.TranscriptSecurity
import OwfCommit.Circuits.OneWayness
import OwfCommit.Circuits.PrivateRegisters.Complete
import OwfCommit.Strings.External.SignalComplete

/-!
# Uniform finite-gate circuits, full transcripts and public string lengths

The same commitment protocol supports bit commitments, string commitments and
arguments for NP. The verifier may retain quantum memory entangled with a
reference system. Simulation includes a classical record of public events.

For strings, the scheduled length can be given as a public input. Its
polynomial bound controls cost without requiring an algorithm to compute the
schedule from the security parameter.
-/
namespace OwfCommit.CircuitConsequences

open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)
open MachineNP (IsNP)
open TranscriptBuffer (Processor)
open TranscriptCircuit (Simulator SlotsDecoder)
open PrivateDimension (Selector selector)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3300

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

/--
Security and implementation guarantees for the protocol derived from `h`.
Flagged printers and finite programs realize exactly the same inverter
distributions, including failure. A single simulator construction works
across dimension selectors and NP relations. At private dimensions that
are not powers of two, the verifier is idle.
-/
structure Result : Prop where
  recorded : TranscriptSecurity.Result h
  tapes : FlaggedInverter.Printed.Hard f
  laws : ∀ p : InverterLaw d, FlaggedInverter.Printed.Expresses d p ↔
    ∃ B : FairTapeMachine.Code UniformInverter.backend d, B.run = p
  lengths : PublicLength.Circuit.Complete (protocol h.secure)
  arguments : ∃ (U : Processor) (T : Simulator U),
    (∀ C : Selector, PrivateDimension.Complete C (protocol h.secure) T) ∧
      ∀ R, IsNP R → TranscriptSecurity.Argument h T R

/--
Combine transcript simulation with equality of inverter distributions and
the public-length security bounds for the same protocol.
-/
theorem of_recorded_security (z : TranscriptSecurity.Result h) : Result h := by
  obtain ⟨U,T,t,arguments⟩ := z.arguments
  exact ⟨z,(FlaggedInverter.Printed.hard_iff f h.1.width).mpr z.original.flagged,
    FlaggedInverter.Printed.exact_law h.1.width,
    PublicLength.Circuit.security_with_public_input h.secure,U,T,
    fun C => PrivateDimension.complete C t,arguments⟩

/--
Obtain commitment and argument security, including recorded verifier views
and externally specified public lengths, from circuit one-wayness.
-/
theorem security_with_transcripts_and_lengths : Result h := of_recorded_security h (TranscriptSecurity.security_with_transcripts h)

/--
Let `m` be a polynomially bounded public length. For every fixed uniform
sender, one negligible bound covers each initial public signal and each
tested prefix length up to `m n`. These are fixed choices at parameter
`n`. The statement does not quantify over stopping rules that observe the
run.
-/
theorem security_for_public_length (m : ℕ → ℕ) (p : Poly id m) :
    CircuitPublicLength.Scheduled (protocol h.secure) m ∧
    FrontierCircuit.Strings.Binding (protocol h.secure) m ∧
    PublicLength.Circuit.Binding (protocol h.secure) m m ∧
    PublicLength.Circuit.Simultaneous (protocol h.secure) m m := by
  have z := (security_with_transcripts_and_lengths h).lengths
  have a := z.ordinary.all m p
  exact ⟨a.1,a.2.1,z.supplied m p,z.uniform m m p p⟩

/--
Choose a private-dimension selector and a transcript decoder before the
one-way family. For each family, choose a simulator construction before
the NP relation or any true sample.
-/
theorem common_selector_and_decoder :
    ∃ (C : Selector) (U : Processor) (L : SlotsDecoder U),
      ∀ (w : ℕ → ℕ) (g : FunctionFamily w) (a : OWF g),
        ∃ T : Simulator U, T.reader = L ∧ PrivateDimension.Complete C (protocol a.secure) T ∧
          ∀ R, IsNP R → TranscriptSecurity.Argument a T R := by
  obtain ⟨U,L,mk⟩ := TranscriptSecurity.common_transcript_decoder
  refine ⟨selector,U,L,fun w g a => ?_⟩
  obtain ⟨T,e,t,r⟩ := mk w g a
  exact ⟨T,e,PrivateDimension.complete selector t,r⟩

/--
Use hardness for valid circuits with a leading success bit followed by an
`n`-bit candidate.
-/
theorem of_flagged (evaluation : CanonicalCircuit.Evaluated f)
    (hard : FlaggedInverter.Hard f) : ∃ a : OWF f, Result a := by
  obtain ⟨a,_⟩ := UniformCircuitSecurity.of_flagged evaluation hard
  exact ⟨a,security_with_transcripts_and_lengths a⟩

/--
Use hardness for polynomial-time printers of candidate circuits with `n`
output bits. Invalid tapes receive zero success probability.
-/
theorem of_candidate_printers (evaluation : CanonicalCircuit.Evaluated f)
    (hard : CanonicalCircuit.PrintedHard f) : ∃ a : OWF f, Result a := by
  obtain ⟨a,r⟩ := TranscriptSecurity.of_printers evaluation hard
  exact ⟨a,of_recorded_security a r⟩

/--
Allow arbitrary polynomial-time printers of circuits with a leading
success bit. Malformed tapes denote certain failure.
-/
theorem of_flagged_printers (evaluation : CanonicalCircuit.Evaluated f)
    (hard : FlaggedInverter.Printed.Hard f) : ∃ a : OWF f, Result a :=
  of_flagged evaluation ((FlaggedInverter.Printed.hard_iff f evaluation.width).mp hard)

/--
Exact evaluation and hardness for finite machines give the circuit
conclusions for the very same commitment protocol.
-/
theorem of_machine (M : UniformWordMachine.Machine)
    (computes : ∀ n x, StackProgramCompose.Outputs M n (UniformInverter.inputWord n x)
      (List.ofFn (f n x)))
    (hard : ∀ B : FairTapeMachine.Code UniformInverter.backend d,
      Negligible (inversionProbability f B.run)) :
    ∃ a : OWF f, Result a ∧ protocol a.secure =
      protocol (Theorems.owf_of_total_evaluator M computes hard) :=
  let a := (owf_iff_machine f).mpr ⟨M,computes,hard⟩
  ⟨a,security_with_transcripts_and_lengths a,rfl⟩

/--
Start from existence in the machine model. The resulting family is
existentially quantified, so the construction may change its output
representation.
-/
theorem of_existence
    (old : ∃ (w : ℕ → ℕ) (g : FunctionFamily w),
      IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend w) g) :
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w) (a : OWF g), Result a := by
  obtain ⟨w,g,a,r⟩ := TranscriptSecurity.of_existence old
  exact ⟨w,g,a,of_recorded_security a r⟩

end
end OwfCommit.CircuitConsequences
