import OwfCommit.Circuits.Printing.Kept
import OwfCommit.Circuits.Printing.Decoded
import OwfCommit.Circuits.Printing.PreparedCost

/-!
# Fixed circuits as graph provers

For each size there are two gate lists. The first produces the joint
statement and memory. The same second list is used in every invocation,
including at different repetitions and different public input lengths.
Only positive-mass outcomes must be false.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open ArgumentReduction RelationExecution ProverInstruments
open CircuitModel (Strategy falseExperiment graphStrategy)
open CircuitContinuation (idle)
open SharedOpeningProgram (Program Query)
open CircuitAdaptiveGraph (paths)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000
set_option maxRecDepth 3100

/--
A source supported on false statements and one continuation circuit
operating on its retained register. The two stages share a private width.
-/
structure Station (R : Relation) where
  first : Origin
  only : first.FalseOnly R
  later : Box first.data

def Box.act {q : ℕ → ℕ} (B : Box q) (n d : ℕ) (w : Message) : Action Message d :=
  if e : 2^q n = d then e ▸ B.move (B.clip n w) else idle d

theorem Box.at_width {q : ℕ → ℕ} (B : Box q) (n : ℕ) (w : Message) :
    B.act n (2^q n) w = B.move (B.clip n w) := by
  rw [act,dite_eq_left rfl]

namespace Station
variable {R : Relation} (A : Station R)

def strategy : Strategy R where
  generate n := (A.first.generate n A.only).law
  start n x G := A.later.first n (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  moves _ n x G d := {
    send j e earlier t c := A.later.act n d (Query.send n ⟨x,G,j,earlier,c,d⟩ e t).encode
    answer j t b c := A.later.act n d (Query.answer n ⟨x,G,j,t,c,d⟩ b).encode }

def install : CircuitFreshGraph.Prover R :=
  ⟨A.first.install,(A.first.false_iff R).mp A.only,
    Box.install A.first A.later .graph,fun _ => rfl⟩

theorem generated : A.strategy.generate = A.install.strategy.generate := by
  funext n
  simp only [strategy,Origin.generate_eq]
  rfl

theorem memory (n : ℕ) (z : FalseSample R) (h : z ∈ (A.strategy.generate n).support) :
    z.prover.dim = 2^A.first.data n := by
  rw [A.generated] at h
  exact A.install.dimension n z h

/--
Installing the prover preserves and reflects the condition that the source
generates only false statements.
-/
theorem supported : A.first.FalseOnly R ↔ A.install.target.device.denote.FalseOnly R :=
  (A.first.false_iff R).trans A.install.supported

end Station

def games (R : Relation) : FalseRuns R :=
  (CircuitModel.family (Station.strategy (R := R))).machines.falseRuns WireSoundness.verifier

/--
Equality of the joint initial distribution and of paths from every
supported sample, for every reduction, protocol and number of repetitions.
-/
structure SameGames {R : Relation} (A B : Strategy R) : Prop where
  generated : A.generate = B.generate
  path : ∀ {K : ReductionModel} (D : WitnessPreservingReduction K R) (P : BitProtocol)
    n, ∀ z ∈ (A.generate n).support, ∀ k, paths D P A n z k = paths D P B n z k

namespace SameGames

variable {R : Relation} {A B : Strategy R} (h : SameGames A B)
include h

theorem history_eq {K : ReductionModel} (D : WitnessPreservingReduction K R) (P : BitProtocol)
    (n k : ℕ) : CircuitFreshGraph.Prover.history D P A n k = CircuitFreshGraph.Prover.history D P B n k := by
  rw [CircuitFreshGraph.Prover.history,CircuitFreshGraph.Prover.history,← h.generated,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport (A.generate n))
  funext y hy
  rw [h.path D P n y hy k]

theorem experiment {K : ReductionModel} (D : WitnessPreservingReduction K R) (P : BitProtocol) :
    falseExperiment D P A = falseExperiment D P B :=
  CircuitAdaptiveGraph.experiment_of_paths D P A B h.generated (h.path D P)

theorem symm : SameGames B A := by
  refine ⟨h.generated.symm,?_⟩
  intro K D P n z hz k
  rw [← h.generated] at hz
  exact (h.path D P n z hz k).symm

theorem trans {C : Strategy R} (g : SameGames B C) : SameGames A C := by
  refine ⟨h.generated.trans g.generated,?_⟩
  intro K D P n z hz k
  apply (h.path D P n z hz k).trans
  rw [h.generated] at hz
  exact g.path D P n z hz k

end SameGames
end
end OwfCommit.PrintedCircuit.Static.Window
