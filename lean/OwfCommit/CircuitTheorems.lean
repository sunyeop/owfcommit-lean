import OwfCommit.Circuits.PrintedSecurity
import OwfCommit.Circuits.Printing.Bridge
import OwfCommit.Circuits.Printing.Common
import OwfCommit.Circuits.Printing.Shared
import OwfCommit.Circuits.Printing.PreparedCost
import OwfCommit.Circuits.Printing.Lists
import OwfCommit.Circuits.Printing.Games
import OwfCommit.Circuits.Printing.View
import OwfCommit.Circuits.Printing.Attempts
import OwfCommit.Circuits.Printing.ProverCost
import OwfCommit.Circuits.Printing.FullReadoutSecurity

/-!
# Security for participants specified by length-uniform circuits

The sender, statement source, prover continuation and verifier receive
classical data on basis wires. A deterministic printer chooses each circuit
from the input length alone. Each invocation charges for generating the
circuit and looking up its gates.

The simulator receives the statement, security parameter and private
dimension, together with the private register. Its output includes a record
of the public events. When the private dimension is not a power of two the
verifier's guard selects idle behavior, and the simulator leaves that
register untouched.

One commitment protocol yields arguments for every NP relation. The
transcript decoder can be fixed before the one-way family. Each relation then
admits one reduction supporting a precomputed verifier gate list and both
prover readout conventions.
-/
namespace OwfCommit.CircuitTheorems

open ArgumentReduction
open ArgumentTheorem (ArgumentSecurity)
open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)
open MachineNP (IsNP)
open PrintedCircuit.Static (Sender Prover Verifier Panel Machine Close Prepared)
open PrintedCircuit.Static.Window (Station)
open PrivateDimension (Selector)
open TranscriptCircuit (Simulator SlotsDecoder)
open SZKApproximateRepeats (RoundFamily)
open TranscriptBuffer (Processor)
open UniformDirectedCompiler (Compiler)
open SharedOpeningProgram (Hardware)
open FrontierCircuit (Device)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000
set_option maxRecDepth 3400

variable {R : Relation} (D : Compiler R) {U : Processor} (L : SlotsDecoder U)
  (P : BitProtocol)

local notation "D₀" => D.toBinary.toReduction

/--
Security for a fixed reduction `D`, log decoder `L` and commitment
protocol `P`. The false-statement source may retain quantum memory for
subsequent moves. For each verifier, one simulator works for every allowed
input and every finite statistic of the public event log. The dimension
selector may affect the running-time bound.
-/
structure Argument : Prop where
  honest : FrontierCircuit.Honest.Argument P D
  games : ∃ (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware),
    ArgumentSecurity D₀ (PrintedCircuit.Static.runs R) (PrintedCircuit.Static.views D₀ S s) P ∧
      RetainedView.Readouts (R := R) (PrintedCircuit.Static.views D₀ S s) P
        (PrintedCircuit.Static.select s)
  reused : ∃ (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware),
    PrintedCircuit.Static.Window.Argument P D₀ S s ∧
      ArgumentSecurity D₀ (PrintedCircuit.Static.runs R) (PrintedCircuit.Static.views D₀ S s) P ∧
      RetainedView.Readouts (R := R) (PrintedCircuit.Static.views D₀ S s) P
        (PrintedCircuit.Static.select s)
  prepared : ∀ A : Prepared R,
    Negligible (fun n => CircuitModel.falseExperiment D₀ P A.strategy n true)
  provers : ∀ A : Prover R,
    (A.source.FalseOnly R ↔ A.install.target.device.denote.FalseOnly R) ∧
    ∃ (B : Panel A.source.circuit) (G : Panel A.later.circuit), A.Cost B G D₀ P
  verifiers : ∀ V : Verifier, ∃ G : Panel V.circuit, V.Cost G D₀ P
  simulation : ∀ V : Verifier, ∃ M : Machine, Close D L V P M ∧
    ∀ C : Selector, ∃ (G : Panel M.family) (t : ℕ → ℕ), M.Timetable L C G t

/--
Choose a finite verifier and a polynomial cutoff on request size. A framed
circuit implements the guarded verifier on every query. One simulator
approximates both real views with the same error bound, including the
private output, reference and selected log statistic.
-/
theorem Argument.guarded_verifier {D : Compiler R} {L : SlotsDecoder U} {P : BitProtocol}
    (a : Argument D L P) (N : Hardware) (c k : ℕ) :
    ∃ V : Verifier, V.coefficient = c ∧ V.degree = k ∧ V.form = .framed ∧ V.Implements N ∧
      (∃ G : Panel V.circuit, V.Cost G D.toBinary.toReduction P) ∧
      ∃ M : Machine, V.Common D L P M ∧
        ∀ C : Selector, ∃ (G : Panel M.family) (t : ℕ → ℕ), M.Timetable L C G t := by
  obtain ⟨V,r,s,g,h⟩ := PrintedCircuit.Static.Verifier.framed_of_program N c k
  obtain ⟨M,b,u⟩ := a.simulation V
  exact ⟨V,r,s,g,h,a.verifiers V,M,(V.common_iff D L P M).mpr b,u⟩

/--
For each finite verifier run without a request guard, one uniform family
of framed circuits agrees with it on sessions of `P`. The family and the
simulator are chosen before the true instance, witness, auxiliary state
and statistic of the event log.
-/
def FiniteVerifierSecurity : Prop :=
  ∀ N : Hardware, ∃ V : Verifier, V.form = .framed ∧ V.Implements N ∧ V.Sessions P N ∧
    (∃ G : Panel V.circuit, V.Cost G D₀ P) ∧
    ∃ M : Machine, V.Shared D L P M ∧
      ∀ C : Selector, ∃ (G : Panel M.family) (t : ℕ → ℕ), M.Timetable L C G t

/--
Use agreement on observed sessions to pass from the circuit view to the
native finite verifier without imposing an external request cutoff.
-/
theorem Argument.finite_verifier {D : Compiler R} {L : SlotsDecoder U} {P : BitProtocol}
    (a : Argument D L P) (r : Verifier.Agreement P) : FiniteVerifierSecurity D L P := by
  intro N
  obtain ⟨V,g,h,e⟩ := r.from_finite N
  obtain ⟨M,b,u⟩ := a.simulation V
  exact ⟨V,g,h,e,a.verifiers V,M,(V.shared_iff D L P M).mpr b,u⟩

/--
Simulation with a padded verifier. Its public size parameters determine
one gate list for the entire session. The queries and replies may still
vary adaptively through the values on the input wires.
-/
def PrecomputedVerifierSecurity : Prop :=
  ∀ N : Hardware, ∃ V : Verifier, V.form = .padded ∧ V.Before ∧ V.Implements N ∧ V.Sessions P N ∧
    (∃ G : Panel V.circuit, V.Cost G D₀ P) ∧
    ∃ M : Machine, V.Shared D L P M ∧
      ∀ C : Selector, ∃ (G : Panel M.family) (t : ℕ → ℕ), M.Timetable L C G t

/--
Choose the padded circuit from the finite verifier and use its session
agreement to share a simulator between the two real executions.
-/
theorem Argument.precomputed_verifier {D : Compiler R} {L : SlotsDecoder U} {P : BitProtocol}
    (a : Argument D L P) (r : PrintedCircuit.Static.Before P) : PrecomputedVerifierSecurity D L P := by
  intro N
  obtain ⟨V,g,ready,h,e⟩ := r.finite N
  obtain ⟨M,b,u⟩ := a.simulation V
  exact ⟨V,g,ready,h,e,a.verifiers V,M,(V.shared_iff D L P M).mpr b,u⟩

/--
Transfer adaptive security to length-uniform circuit participants. The
simulator uses the decoder of `T`, and the prover translation preserves
the condition that every generated statement is false.
-/
theorem argument_of_adaptive_security (p : Poly id P.rounds)
    (honest : FrontierCircuit.Honest.Argument P D)
    (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware)
    (old : FreshAncilla.Security D₀ S s P)
    (T : Simulator U) (fixed : PrintedCircuit.Printed D T P) :
    Argument D T.reader P := by
  have r := PrintedCircuit.Static.secure_with D₀ S s P old
  refine ⟨honest,⟨S,s,PrintedCircuit.Static.security D₀ S s P old,RetainedView.readouts_of_secure_simulator r⟩,
    ⟨S,s,PrintedCircuit.Static.Window.argument P D₀ S s p old,
      PrintedCircuit.Static.security D₀ S s P old,RetainedView.readouts_of_secure_simulator r⟩,
    fun A => A.sound D₀ P old,?_,?_,fun V => V.simulated D P fixed⟩
  · intro A
    obtain ⟨B⟩ := PrintedCircuit.Static.Family.panel A.source.uniform
    obtain ⟨G⟩ := PrintedCircuit.Static.Family.panel A.later.uniform
    exact ⟨A.supported,B,G,A.cost B G D₀ P p⟩
  · intro V
    obtain ⟨G⟩ := PrintedCircuit.Static.Family.panel V.uniform
    exact ⟨G,V.cost G D₀ P p⟩

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

local notation "P₀" => protocol h.secure

/--
Choose a reduction for `R` while keeping the protocol and the simulator's
transcript decoder fixed.
-/
theorem argument_of_np (T : Simulator U) (z : PrintedCircuitSecurity.Arguments h T) (r : IsNP R) :
    ∃ D : Compiler R, Argument D T.reader P₀ := by
  obtain ⟨C,_,_,hon,_,_,_,s,_,_,_,_,_,_,_,_,a,_⟩ := z.native R r
  have p := StringCommitment.length_poly (StringCommitment.public_protocol h.secure).rounds
  exact ⟨C,argument_of_adaptive_security C P₀ p hon _ s a.security T (z.fixed C)⟩

/--
Commitment and NP argument guarantees for the protocol constructed from
`h`. The commitment fields include perfect correctness, statistical hiding
and collapse binding. The argument fields use one transcript processor and
decoder across all NP relations.
-/
structure Result : Prop where
  /-- Core security results, including externally provided string lengths. -/
  prior : PrintedCircuitSecurity.Result h
  /-- Two-way simulation of framed and parsed queries with retained registers. -/
  ports : PrintedCircuit.Static.Bridge
  /-- Preservation of the initial statement and prover memory on supported branches. -/
  sources : PrintedCircuit.Static.Sources
  /-- Agreement of monitored verifier sessions, including the public transcript. -/
  sessions : Verifier.Agreement P₀
  /-- Gate lists chosen from public bounds before the interaction starts. -/
  lists : PrintedCircuit.Static.Before P₀
  /-- Agreement of the games when a fixed circuit is reused at each invocation. -/
  fixed : PrintedCircuit.Static.Window.Agreement P₀
  /-- Security of the commitment with a reusable circuit and a bounded readout window. -/
  reuse : PrintedCircuit.Static.Window.Commitment P₀
  /-- Agreement of the games with a separate tape for all measurement outcomes. -/
  full : PrintedCircuit.Static.Window.FullAgreement P₀
  /-- Security with access to the full measurement tape, including at a full input window. -/
  fullCommitment : PrintedCircuit.Static.Window.FullCommitment P₀
  /-- Uniform circuit implementations of the honest parties. -/
  honest : FrontierCircuit.Honest.Commitment P₀
  efficient : Sender.execution.uniformClassicalP P₀
  correct : PerfectlyCorrect P₀
  statistical : StatisticallyHiding Sender.execution P₀
  binding : CollapseBinding Sender.execution P₀
  /-- Realization of each sender and a time bound including circuit access. -/
  senders : ∀ A : Sender, CircuitFreshParticipant.Physical P₀ A.install ∧
    ∃ G : Panel A.circuit, A.Cost G P₀
  /-- A common transcript decoder and a witness-preserving reduction for each NP relation. -/
  arguments : ∃ (H : Processor) (T : Simulator H), PrintedCircuitSecurity.Arguments h T ∧
    ∀ R, IsNP R → ∃ D : Compiler R, Argument D T.reader P₀

/--
Use exact participant simulations to extend security from a length-uniform
simulator to length-uniform senders, statement sources, provers and
verifiers.
-/
theorem of_printed_security (z : PrintedCircuitSecurity.Result h) : Result h := by
  obtain ⟨H,T,a⟩ := z.arguments
  have p := StringCommitment.length_poly (StringCommitment.public_protocol h.secure).rounds
  have t := FixedExecution.commitment h.secure
  have b := Sender.secure h
  refine ⟨z,PrintedCircuit.Static.exact_interactive_simulation,PrintedCircuit.Static.sources,Verifier.agreement h.secure,
    PrintedCircuit.Static.fixed_lists h.secure,
    PrintedCircuit.Static.Window.agreement P₀ p,PrintedCircuit.Static.Window.commitment h.secure,
    PrintedCircuit.Static.Window.full_protocol h.secure,
    PrintedCircuit.Static.Window.full_commitment h.secure,
    z.prior.recorded.original.honest,t.1,t.2.1,t.2.2.1,b.1,?_,
    H,T,a,fun _ r => argument_of_np h T a r⟩
  intro A
  obtain ⟨G⟩ := PrintedCircuit.Static.Family.panel A.uniform
  exact ⟨b.2 A,G,A.cost G P₀ p⟩

/--
A one-way family in the fixed gate model yields a classical bit commitment
and an argument for each NP relation. Security holds against
length-uniform circuit participants, with a length-uniform simulator for
each verifier.
-/
theorem commitments_and_zk : Result h := of_printed_security h (PrintedCircuitSecurity.security_by_input_length h)

/--
Fix one transcript decoder for all NP relations. For each relation, one
reduction suffices for every finite verifier run on its original inputs.
-/
theorem Result.finite_verifier {h : OWF f} (z : Result h) :
    ∃ (H : Processor) (T : Simulator H), PrintedCircuitSecurity.Arguments h T ∧
      ∀ R, IsNP R → ∃ D : Compiler R, Argument D T.reader (protocol h.secure) ∧
        FiniteVerifierSecurity D T.reader (protocol h.secure) := by
  obtain ⟨H,T,p,a⟩ := z.arguments
  refine ⟨H,T,p,fun R r => ?_⟩
  obtain ⟨D,b⟩ := a R r
  exact ⟨D,b,b.finite_verifier z.sessions⟩

/--
For each finite verifier, one simulator handles both its native execution
and the padded circuit with its gate list fixed before interaction.
-/
theorem Result.precomputed_verifier {h : OWF f} (z : Result h) :
    ∃ (H : Processor) (T : Simulator H), PrintedCircuitSecurity.Arguments h T ∧
      ∀ R, IsNP R → ∃ D : Compiler R, Argument D T.reader (protocol h.secure) ∧
        PrecomputedVerifierSecurity D T.reader (protocol h.secure) := by
  obtain ⟨H,T,p,a⟩ := z.arguments
  refine ⟨H,T,p,fun R r => ?_⟩
  obtain ⟨D,b⟩ := a R r
  exact ⟨D,b,b.precomputed_verifier z.lists⟩

/--
The two prover readout conventions share a reduction and a family of
verifier views. The full reader can use every measured bit even when the
incoming query fills its port. The retained verifier readouts are
unchanged.
-/
def SecurityForBothReaders (D : Compiler R) (P : BitProtocol) : Prop :=
  ∃ (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware),
    PrintedCircuit.Static.Window.FullArgument P D.toBinary.toReduction S s ∧
      PrintedCircuit.Static.Window.Argument P D.toBinary.toReduction S s ∧
      RetainedView.Readouts (R := R) (PrintedCircuit.Static.views D.toBinary.toReduction S s) P
        (PrintedCircuit.Static.select s)

/--
Use the full-readout simulation to extend security of the bounded reader,
keeping the verifier views and retained readouts fixed.
-/
theorem Argument.both_readers {D : Compiler R} {L : SlotsDecoder U} {P : BitProtocol}
    (a : Argument D L P) (g : PrintedCircuit.Static.Window.FullAgreement P) :
    SecurityForBothReaders D P := by
  obtain ⟨S,s,b,_,r⟩ := a.reused
  exact ⟨S,s,PrintedCircuit.Static.Window.full_argument _ _ _ _ g b,b,r⟩

/--
For each NP relation, the same reduction supports a precomputed verifier
gate list and both prover readout conventions. The transcript decoder is
chosen before the relation.
-/
theorem Result.precomputed_verifier_and_both_readers {h : OWF f} (z : Result h) :
    ∃ (H : Processor) (T : Simulator H), PrintedCircuitSecurity.Arguments h T ∧
      ∀ R, IsNP R → ∃ D : Compiler R, Argument D T.reader (protocol h.secure) ∧
        PrecomputedVerifierSecurity D T.reader (protocol h.secure) ∧ SecurityForBothReaders D (protocol h.secure) := by
  obtain ⟨H,T,p,a⟩ := z.precomputed_verifier
  refine ⟨H,T,p,fun R r => ?_⟩
  obtain ⟨D,b,c⟩ := a R r
  exact ⟨D,b,c,b.both_readers z.full⟩

/--
After choosing a reduction, allow any circuit preparation supported on
false statements, followed by a generated prover device. Acceptance is
negligible over the joint experiment of preparation and interaction. The
cost bounds cover both stages.
-/
theorem Result.soundness_with_preparation {h : OWF f} (z : Result h) (r : IsNP R) :
    ∃ D : Compiler R, ∀ A : Prepared R,
      Negligible (fun n => CircuitModel.falseExperiment D.toBinary.toReduction
        (protocol h.secure) A.strategy n true) ∧
      (∃ B : Panel A.first.circuit, A.first.Cost B) ∧
      Device.ProverCost D.toBinary.toReduction (protocol h.secure) A.install.target ∧
      A.install.target.strategy = A.strategy := by
  obtain ⟨_,_,_,a⟩ := z.arguments
  obtain ⟨D,b⟩ := a R r
  exact ⟨D,fun A => ⟨b.prepared A,A.physical _ h.secure⟩⟩

/--
A single transcript processor and decoder work for all one-way families
and all NP relations. The reduction may depend on the relation and the
simulator may depend on the verifier.
-/
theorem uniform_decoder_for_all_relations :
    ∃ (H : Processor) (L : SlotsDecoder H),
      ∀ (w : ℕ → ℕ) (g : FunctionFamily w) (a : OWF g),
        ∀ R, IsNP R → ∃ D : Compiler R, Argument D L (protocol a.secure) := by
  obtain ⟨H,B,c⟩ := PrintedCircuitSecurity.common_transcript_decoder
  refine ⟨H,B,fun w g a R r => ?_⟩
  obtain ⟨T,e,u⟩ := c w g a
  rw [← e]
  exact argument_of_np a T u r

/--
Start with exact machine evaluation and hardness against clocked machine
inverters. The circuit theorem uses the same function family and produces
the same protocol as the machine construction.
-/
theorem of_machine_one_wayness (M : UniformWordMachine.Machine)
    (computes : ∀ n x, StackProgramCompose.Outputs M n (UniformInverter.inputWord n x)
      (List.ofFn (f n x)))
    (hard : ∀ B : FairTapeMachine.Code UniformInverter.backend d,
      Negligible (inversionProbability f B.run)) :
    ∃ a : OWF f, Result a ∧ protocol a.secure =
      protocol (Theorems.owf_of_total_evaluator M computes hard) := by
  obtain ⟨a,z,e⟩ := PrintedCircuitSecurity.of_machine M computes hard
  exact ⟨a,of_printed_security a z,e⟩

/--
Derive circuit security from inversion hardness for polynomial-time
printers. A malformed tape or a zero success bit counts as failure.
-/
theorem of_flagged_printers (evaluation : CanonicalCircuit.Evaluated f)
    (hard : FlaggedInverter.Printed.Hard f) : ∃ a : OWF f, Result a := by
  obtain ⟨a,z⟩ := PrintedCircuitSecurity.of_flagged_printers evaluation hard
  exact ⟨a,of_printed_security a z⟩

end
end OwfCommit.CircuitTheorems
