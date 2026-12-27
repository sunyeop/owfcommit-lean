import OwfCommit.Circuits.Printing.Prepared
import OwfCommit.Circuits.Printing.ProverCost
import OwfCommit.Circuits.Ancillas.Views

/-!
# Soundness after an arbitrary physical initialization

The charge for the first call includes the unary generator and gate
lookups as well as the bounded classical reader. It holds at each
supported statement and posterior, before any graph is chosen.
-/
namespace OwfCommit.PrintedCircuit.Static

open ArgumentReduction RelationExecution
open CircuitModel (falseExperiment graphStrategy Strategy)
open CircuitAdaptiveSource.Source (workspace)
open SharedOpeningProgram (Hardware Program)
open WordAlgorithmGrowth (Poly)
open SZKApproximateRepeats (RoundFamily)
open InputSizedVerifier (native)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
set_option maxRecDepth 3400

namespace Origin

variable (A : Origin) (B : Panel A.circuit)

def firstCost (n : ℕ) := B.run (CircuitAdaptiveSource.request n).length

def total (n : ℕ) := A.firstCost B n + A.install.time n

structure Cost : Prop where
  circuit : ∀ n, B.Bounds n
  source : A.install.Cost
  bound : Poly id (A.total B)
  sample : ∀ R (h : A.FalseOnly R) n z, z ∈ (A.generate n h).law.support →
    ∃ b : A.Outcome n, A.mass n b ≠ 0 ∧ A.statement n b = z.statement ∧
      workspace (A.install.posterior n (A.index n b)) = z.prover ∧
        A.firstCost B n + A.install.actual n (A.install.readout n (A.index n b)) ≤ A.total B n

theorem cost : A.Cost B := by
  have p : Poly id (A.firstCost B) :=
    B.run_poly.compose (a := fun n => (CircuitAdaptiveSource.request n).length)
      CircuitAdaptiveSource.fits
  refine ⟨B.bounds,A.install.cost,p.add A.install.time_poly,?_⟩
  intro R h n z e
  rw [generate_eq] at e
  obtain ⟨i,u,l,t,b⟩ := A.install.sample_cost _ n z e
  obtain ⟨a,rfl⟩ := (A.index n).surjective i
  exact ⟨a,by rw [weight]; exact u,(A.read n a).symm.trans l,t,Nat.add_le_add_left b _⟩

end Origin

namespace Prepared
variable {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R)
  (P : BitProtocol) (A : Prepared R)

theorem installed : A.install.target.strategy = A.strategy :=
  A.install.same.trans A.strategy_eq_install.symm

theorem experiment :
    falseExperiment D P A.strategy =
      (FrontierCircuit.Device.runs R).experiment D P A.install.target := by
  rw [FrontierCircuit.Device.runs_eq,A.installed]

/--
For each prepared prover, the probability of acceptance is negligible over
the joint experiment of statement preparation and interaction.
-/
theorem sound {S : RoundFamily native} {s : FrontierCircuit.Device → Hardware}
    (old : FreshAncilla.Security D S s P) :
    Negligible (fun n => falseExperiment D P A.strategy n true) := by
  rw [experiment]
  exact old.games.sound A.install.target

/--
Bound the initial circuit and the installed prover separately. The
installed device has exactly the specified strategy.
-/
theorem physical {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    (∃ B : Panel A.first.circuit, A.first.Cost B) ∧
    FrontierCircuit.Device.ProverCost D (protocol hf) A.install.target ∧
    A.install.target.strategy = A.strategy := by
  obtain ⟨B⟩ := Family.panel A.first.uniform
  exact ⟨⟨B,A.first.cost B⟩,FrontierCircuit.Device.prover_cost hf D _,A.installed⟩

end Prepared

/--
Exact correspondence of finite programs and uniform sources, including
joint statement and memory distributions, support on false statements,
complete prover strategies and polynomial preparation costs.
-/
structure Sources : Prop where
  joint : ∀ T : Origin.Samples, (∃ M : Hardware, Origin.finite M = T) ↔
    ∃ A : Origin, A.experiment = T
  support : ∀ (M : Hardware) (A : Origin), A.experiment = Origin.finite M →
    ∀ R, A.FalseOnly R ↔ (CircuitModel.machine M).FalseOnly R
  generated : ∀ R (T : ℕ → PMF (FalseSample R)),
    (∃ (M : Hardware) (b : (CircuitModel.machine M).FalseOnly R),
       (fun n => ((CircuitModel.machine M).generate b n).law) = T) ↔
    ∃ (A : Origin) (a : A.FalseOnly R), (fun n => (A.generate n a).law) = T
  strategies : ∀ R (T : Strategy R), (∃ M : Program R, graphStrategy R M = T) ↔
    ∃ A : Prepared R, A.strategy = T
  cost : ∀ A : Origin, ∃ B : Panel A.circuit, A.Cost B

theorem sources : Sources := by
  refine ⟨Origin.experiments_iff,fun _ _ => Origin.promise,Origin.false_samples_iff,
    fun _ => Prepared.strategy_iff,?_⟩
  intro A
  obtain ⟨B⟩ := Family.panel A.uniform
  exact ⟨B,A.cost B⟩

end
end OwfCommit.PrintedCircuit.Static
