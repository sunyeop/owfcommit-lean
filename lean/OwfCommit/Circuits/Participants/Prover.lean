import OwfCommit.Circuits.Control.Control
import OwfCommit.Protocol.Traffic.CompactGraph

/-!
# The false-instance source and adaptive graph prover

Falsity is checked on the support of the measurement, before any graph or
challenge is selected. The experiment uses the conditional private state
from that very measurement.
-/
namespace OwfCommit.CircuitModel

open ArgumentReduction RelationExecution ClassicalInteraction ProverInstruments
open SharedOpening (blankState)
open SharedOpeningProgram (Query Hardware guarded Program uniformFamily uniformGenerators)
open NPGenerator (Generator Output statement)
open FiniteGateSet (basis)

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {R : Relation}

namespace Interface
variable (A : Interface)

def sourceInput (n : ℕ) (i : Fin (2^(A.source n).port.env)) : Message :=
  (Query.source n).encode ++ List.ofFn ((basis (A.source n).port.env).symm i)

def sourceMeasure (n : ℕ) :
    HeavyParentInstrument.Program (Output (A.cap n)) (2^(A.source n).bits) where
  Path := Fin (2^(A.source n).port.env)
  pathFintype := inferInstance
  instrument := ((A.source n).port.measure (C := Unit) (fun _ => none)).instrument
  report i :=
    let s := A.read n (A.sourceInput n i)
    ⟨⟨s.length,Nat.lt_succ_of_le (A.bound n _)⟩,s.get⟩

def FalseOnly (R : Relation) : Prop :=
  ∀ n, ∀ i ∈ (SourceStopExecution.Quantum.law (A.sourceMeasure n).instrument
    (blankState 0)).support, ¬ HasWitness R (A.read n (A.sourceInput n i))

theorem report_eq (n : ℕ) (i : Fin (2^(A.source n).port.env)) :
    statement ((A.sourceMeasure n).report i) = A.read n (A.sourceInput n i) :=
  List.ofFn_get _

def generate (h : A.FalseOnly R) (n : ℕ) : Generator R where
  width := A.cap n
  memory := 2^(A.source n).bits
  initial := blankState 0
  program := A.sourceMeasure n
  falseOnSupport i hi := by rw [A.report_eq]; exact h n i hi

end Interface

/-- An extensional prover can be fed to the existing graph experiment
without choosing any new initial workspace or substituting a statement. -/
structure Strategy (R : Relation) where
  generate : ℕ → PMF (FalseSample R)
  start : ℕ → Message → GraphInstance → Message
  moves : BitProtocol → ℕ → Message → (G : GraphInstance) → (d : ℕ) →
    Circuits Message G.vertices d

def Interface.strategy (A : Interface) (h : A.FalseOnly R) : Strategy R where
  generate n := (A.generate h n).law
  start n x G := A.read n (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  moves _ n x G d := {
    send j e earlier t c := A.act n d (Query.send n ⟨x,G,j,earlier,c,d⟩ e t).encode
    answer j t b c := A.act n d (Query.answer n ⟨x,G,j,t,c,d⟩ b).encode }

def family {T : Type} (S : T → Strategy R) : Family R where
  Program := T
  Control _ _ := Message
  generate A := (S A).generate
  start A := (S A).start
  circuits A := (S A).moves

def falseExperiment {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (A : Strategy R) : ℕ → PMF Bool :=
  ((family (fun _ : Unit => A)).machines.falseRuns WireSoundness.verifier).experiment D P ()

/-- The support test is an equivalence, including the zero-register
fallback. Zero-weight measurement indices impose no condition. -/
theorem machine_false (M : Hardware) (R : Relation) :
    (machine M).FalseOnly R ↔
      (∀ n, let s := SharedOpeningProgram.sourcePhysical M n
            let S := SharedOpening.sourceWord s.word (guarded M.observer) n
              (true::(Query.source n).encode)
            ∀ i ∈ (SourceStopExecution.Quantum.law S.instrument (blankState 0)).support,
              ¬ HasWitness R (statement (S.report i))) := by
  unfold Interface.FalseOnly
  simp_rw [← Interface.report_eq]
  rfl

def asProgram (M : Hardware) (h : (machine M).FalseOnly R) : Program R :=
  ⟨M,(machine_false M R).mp h⟩

abbrev installed (R : Relation) := NPGenerator.install (uniformFamily R) uniformGenerators

def graphStrategy (R : Relation) (M : Program R) : Strategy R where
  generate := (installed R).generate M
  start := (installed R).start M
  moves := (installed R).circuits M

theorem strategy_eq (M : Hardware) (h : (machine M).FalseOnly R) :
    (machine M).strategy h = graphStrategy R (asProgram M h) := by
  unfold Interface.strategy graphStrategy
  congr 1
  funext P n x G d
  congr 1
  · funext j e earlier t c
    exact machine_act M n d (.send n ⟨x,G,j,earlier,c,d⟩ e t)
  · funext j t b c
    exact machine_act M n d (.answer n ⟨x,G,j,t,c,d⟩ b)

/-- Equality of the full joint generator law, before the first prover turn. -/
theorem generated_eq (M : Hardware) (h : (machine M).FalseOnly R) (n : ℕ) :
    ((machine M).generate h n).law = (installed R).generate (asProgram M h) n := rfl

theorem false_experiment_eq {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) {Hist : ℕ → Type} (codec : ∀ n, CompactOpening.Codec (Hist n))
    (M : Hardware) (h : (machine M).FalseOnly R) :
    falseExperiment D P ((machine M).strategy h) =
      (CompactGraph.falseRuns codec (installed R).machines WireSoundness.verifier).experiment
        D P (asProgram M h) := by
  rw [strategy_eq]
  funext n
  simp only [FalseRuns.experiment,CompactGraph.falseRuns,
    CompactGraph.execution_wire,CompactGraph.padded_compact]
  rfl

end
end OwfCommit.CircuitModel
