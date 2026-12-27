import OwfCommit.CircuitTheorems

/-! # Length-only generation, joint execution and separate logs -/
namespace OwfCommit.UniformGenerationChecks

open ArgumentReduction ClassicalInteraction RelationExecution
open PrintedCircuit (Writer Request Control)
open PrintedCircuit.Static (Family Machine Dynamic ByLength Law)
open CanonicalCircuit (OWF describe readCircuit)
open CanonicalCircuit.Validation (width count)
open FiniteGateSet (RawStep)
open GateStream (encodeStep)
open WordAlgorithmPair (pack)
open ProtocolConstructionEndpoint (protocol)
open TranscriptBuffer (Processor)
open TranscriptCircuit (Simulator Subject)
open Cslib.Quantum (Circuit)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
set_option maxRecDepth 2700

private def word := describe 3 [⟨.h 2,false⟩,⟨.cnot 2 1,true⟩,⟨.toffoli 2 1 0,false⟩]

#guard width word == 3
#guard count word == 3
#guard PrintedCircuit.Reader.fetch (pack 0 word) == encodeStep ⟨.h 2,false⟩
#guard PrintedCircuit.Reader.fetch (pack 1 word) == encodeStep ⟨.cnot 2 1,true⟩
#guard PrintedCircuit.Reader.fetch (pack 2 word) == encodeStep ⟨.toffoli 2 1 0,false⟩
#guard CircuitFrames.unpack (pack 0 word) == (0,word)
#guard CircuitFrames.unpack (pack 37 word) == (37,word)
#guard (Request.input ⟨0,[],3⟩) != (Request.input ⟨0,[],4⟩)
#guard (Request.input ⟨0,[true,false],1⟩).length ==
  (Request.input ⟨0,[false,true],1⟩).length

-- The data port and the ordered list of gates depend only on the input length.
example (F : Family) (v w : Message) (e : v.length = w.length) :
    (⟨_,F.device v.length⟩ : Σ q, Circuit q) = ⟨_,F.device w.length⟩ := by
  rw [e]

example (W : Writer) :
    ∃ F : Family, F.Uniform ∧
      ∀ (v : Message) {p l : ℕ} (C : Circuit (p+l)),
        readCircuit (W.output v) = some ⟨p+l,C⟩ →
        ∀ {r} (ρ : JointOperator (2^p) r),
          F.apply v ρ = some ((PrintedCircuit.channel p l C).branch () ρ) := by
  obtain ⟨F,t⟩ := PrintedCircuit.Static.compile W
  exact ⟨F,t.uniform,fun v {_ _} C e {_} ρ => t.native v C e ρ⟩

example (F : Family) (h : F.Uniform) :
    ∃ W : Writer, ∀ (v : Message) {p r : ℕ} (_ : p ≤ F.data v.length)
      (ρ : JointOperator (2^p) r),
      (PrintedCircuit.runAll p (W.output v)).map (fun I => I.branch () ρ) = F.apply v ρ := by
  obtain ⟨W,t⟩ := PrintedCircuit.Static.reverse F h
  exact ⟨W,fun v {_ _} e ρ => t.joint v e ρ⟩

example {p : Message → ℕ} (T : Law p) : Dynamic T ↔ ByLength T :=
  PrintedCircuit.Static.dynamic_iff_by_length T

-- A single source circuit family works for all relations and all input sizes.
example (B : CircuitFreshSource.Source) :
    ∃ F : Family, F.Uniform ∧ ∀ R, B.FalseOnly R ↔
      PrintedCircuit.Static.Initial.FalseOnly R F B.data B.work B.records B.out := by
  obtain ⟨F,h,z⟩ := PrintedCircuitSecurity.uniform_circuit_translations.source B
  exact ⟨F,h.uniform,z⟩

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)
local notation "P₀" => protocol h.secure

example : CollapseBinding CircuitFreshParticipant.execution P₀ :=
  (PrintedCircuitSecurity.security_by_input_length h).prior.recorded.binding

example (R : Relation) (np : MachineNP.IsNP R) :
    ∃ (H : Processor) (S : Simulator H), TranscriptSecurity.Argument h S R ∧
      ∀ D : UniformDirectedCompiler.Compiler R, PrintedCircuit.Printed D S P₀ := by
  obtain ⟨H,S,a⟩ := (PrintedCircuitSecurity.security_by_input_length h).arguments
  exact ⟨H,S,a.native R np,fun D => a.fixed D⟩

include h in
example {R} (D : UniformDirectedCompiler.Compiler R) (A : Subject) :
    ∃ (H : Processor) (S : Simulator H) (M : Machine),
      ∀ (b : Request) {r} (ρ : JointOperator b.d r),
        M.simulate S.reader b ρ = some (PrintedCircuit.observePlan
          (PrivateDimension.plan D.toBinary.toReduction S A b.n b.x b.d) ρ) := by
  obtain ⟨H,S,a⟩ := (PrintedCircuitSecurity.security_by_input_length h).arguments
  obtain ⟨W,C,M,g⟩ := a.fixed D A
  exact ⟨H,S,M,g.joint⟩

example {R} (D : UniformDirectedCompiler.Compiler R) (A : Subject) :
    ∃ (H : Processor) (S : Simulator H) (M : Machine),
      ∀ c k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
        ∀ n (X : TrueSample R), X.statement.length ≤ c*(n+1)^k →
          let O := PrivateDimension.plan D.toBinary.toReduction S A n X.statement X.privateDim
          ∃ v, PrivateDimension.Accurate D.toBinary.toReduction A P₀ n X O v (ε n) ∧
            M.simulate S.reader ⟨n,X.statement,X.privateDim⟩ X.initial =
              some ⟨O.size,O.read,v.state true⟩ := by
  obtain ⟨H,S,a⟩ := (PrintedCircuitSecurity.security_by_input_length h).arguments
  obtain ⟨W,C,M,g⟩ := a.fixed D A
  refine ⟨H,S,M,fun c k => ?_⟩
  obtain ⟨ε,t,e⟩ := g.accuracy c k
  refine ⟨ε,t,fun n X len => ?_⟩
  obtain ⟨_,v,p,_,q⟩ := e n X len
  exact ⟨v,p,q⟩

open PrintedCircuit.Static (Origin Sender Prover Verifier Panel Close)
open UniformDirectedCompiler (Compiler)

-- The generator for every input of the same length prints exactly the same bits.
example {F : Family} (G : Panel F) (v w : Message) (le : v.length = w.length) :
    G.writer.output v = G.writer.output w := by
  rw [G.same v,G.same w,le]

example (F : Family) (h : F.Uniform) :
    ∃ G : Panel F, (∀ n, G.Bounds n) ∧ WordAlgorithmGrowth.Poly id G.run := by
  obtain ⟨G⟩ := Family.panel h
  exact ⟨G,G.bounds,G.run_poly⟩

example (A : Origin) (n : ℕ) (b : A.Outcome n) :
    A.density n b = (A.mass n b).toReal • (A.install.posterior n (A.index n b)).density :=
  A.retained n b

example (A : Origin) (R : Relation) :
    (∀ n i, A.mass n i ≠ 0 → ¬ HasWitness R (A.statement n i)) ↔ A.install.FalseOnly R :=
  A.false_iff R

example (A : Sender) (n : ℕ) : A.game n = A.install.circuit n := A.game_eq n

example {R : Relation} (A : Prover R) :
    A.source.FalseOnly R ↔ A.install.target.device.denote.FalseOnly R := A.supported

example (V : Verifier) : V.act = V.adaptive.act := V.act_eq

example : StatisticallyHiding Sender.execution P₀ ∧ CollapseBinding Sender.execution P₀ :=
  ⟨(CircuitTheorems.commitments_and_zk h).statistical,(CircuitTheorems.commitments_and_zk h).binding⟩

example (A : Sender) : ∃ G : Panel A.circuit, A.Cost G P₀ :=
  ((CircuitTheorems.commitments_and_zk h).senders A).2

-- The same reduction covers soundness and the generated simulator.
example (R : Relation) (np : MachineNP.IsNP R) :
    ∃ (H : Processor) (S : Simulator H) (D : Compiler R),
      (∀ A : Prover R, Negligible (fun n =>
        (PrintedCircuit.Static.runs R).experiment D.toBinary.toReduction P₀ A n true)) ∧
      ∀ V : Verifier, ∃ M : Machine, Close D S.reader V P₀ M ∧
        ∀ C : PrivateDimension.Selector, ∃ (G : Panel M.family) (t : ℕ → ℕ),
          M.Timetable S.reader C G t := by
  obtain ⟨H,S,_,a⟩ := (CircuitTheorems.commitments_and_zk h).arguments
  obtain ⟨D,q⟩ := a R np
  obtain ⟨_,_,games,_⟩ := q.games
  exact ⟨H,S,D,games.sound,q.simulation⟩

end OwfCommit.UniformGenerationChecks
