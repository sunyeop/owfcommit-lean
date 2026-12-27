import OwfCommit.Circuits.Printing.Port
import OwfCommit.Circuits.Printing.Sample
import OwfCommit.Circuits.Ancillas.Graph
import OwfCommit.Circuits.Ancillas.GraphCost

/-!
# Interactive graph provers with two length-uniform circuit families

One family prepares the statement and private memory. A second one acts
on the surviving memory at every later invocation. The support promise
refers only to actual native outcomes of the first circuit.
-/
namespace OwfCommit.PrintedCircuit.Static

open ArgumentReduction RelationExecution ProverInstruments
open CircuitModel (Strategy falseExperiment graphStrategy)
open CircuitContinuation (idle)
open FrontierCircuit (Device)
open CircuitFreshGraph.Prover (history)
open SharedOpeningProgram (Query)
open SharedOpening (decodeReport)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 3000

namespace Sender
variable (A : Sender)

def step (n : ℕ) (w : Message) :=
  A.move n w (fun h => decodeReport (A.answer n (w ++ List.ofFn h)))

def act (n d : ℕ) (w : Message) : Action Message d :=
  if e : 2^A.data n = d then e ▸ A.step n w else idle d

theorem step_eq (n : ℕ) (w : Message) :
    A.step n w = CircuitFreshGraph.measured A.install n w := by
  rw [step,move_eq]
  rfl

theorem act_eq (n d : ℕ) (w : Message) :
    A.act n d w = CircuitFreshGraph.act A.install n d w := by
  simp only [act,step_eq]
  rfl

end Sender

/--
The initial circuit generates only false statements. The later circuit
uses the same private width so that it can act on the retained memory.
-/
structure Prover (R : Relation) where
  source : Origin
  falseOnly : source.FalseOnly R
  later : Sender
  memory : ∀ n, source.data n = later.data n

variable {R : Relation}

namespace Prover
variable (A : Prover R)

def strategy : Strategy R where
  generate n := (A.source.generate n A.falseOnly).law
  start n x G := A.later.answer n (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  moves _ n x G d := {
    send j e earlier t c := A.later.act n d (Query.send n ⟨x,G,j,earlier,c,d⟩ e t).encode
    answer j t b c := A.later.act n d (Query.answer n ⟨x,G,j,t,c,d⟩ b).encode }

def install : CircuitFreshGraph.Prover R :=
  ⟨A.source.install,(A.source.false_iff R).mp A.falseOnly,A.later.install,A.memory⟩

theorem strategy_eq : A.strategy = A.install.strategy := by
  simp only [strategy,Origin.generate_eq,Sender.act_eq]
  rfl

theorem memory_eq (n : ℕ) (z : FalseSample R) (h : z ∈ (A.strategy.generate n).support) :
    z.prover.dim = 2^A.later.data n := by
  rw [strategy_eq] at h
  exact A.install.dimension n z h

/--
Installation preserves and reflects the source's false-statement
condition.
-/
theorem supported : A.source.FalseOnly R ↔ A.install.target.device.denote.FalseOnly R :=
  (A.source.false_iff R).trans A.install.supported

end Prover

def runs (R : Relation) : FalseRuns R :=
  (CircuitModel.family (Prover.strategy (R := R))).machines.falseRuns WireSoundness.verifier

namespace Prover

variable {K : ReductionModel} (D : WitnessPreservingReduction K R) (P : BitProtocol)
  (A : Prover R)

theorem experiment :
    (runs R).experiment D P A = (CircuitFreshGraph.runs R).experiment D P A.install :=
  congrArg (falseExperiment D P) A.strategy_eq

theorem installed :
    (runs R).experiment D P A = (Device.runs R).experiment D P A.install.target :=
  (A.experiment D P).trans (A.install.experiment D P)

theorem history_eq (n k : ℕ) :
    history D P A.strategy n k = history D P A.install.target.strategy n k := by
  rw [strategy_eq]
  exact A.install.history_eq D P n k

theorem program :
    ∃ M : SharedOpeningProgram.Program R,
      (graphStrategy R M).generate = A.strategy.generate ∧
      ∀ {J : ReductionModel} (E : WitnessPreservingReduction J R) (T : BitProtocol),
        (∀ n k, history E T A.strategy n k = history E T (graphStrategy R M) n k) ∧
        (runs R).experiment E T A = falseExperiment E T (graphStrategy R M) := by
  obtain ⟨M,e,h⟩ := A.install.program
  refine ⟨M,by rw [strategy_eq]; exact e,?_⟩
  intro J E T
  rw [strategy_eq,A.experiment]
  exact h E T

end Prover
end
end OwfCommit.PrintedCircuit.Static
