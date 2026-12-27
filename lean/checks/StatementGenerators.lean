import OwfCommit.CircuitTheorems

/-! # Statement and retained workspace, before and after fixing a relation -/
namespace OwfCommit.StatementGeneratorsChecks

open ArgumentReduction RelationExecution
open PrintedCircuit.Static (Origin Prepared Panel)
open CircuitModel (Strategy graphStrategy machine)
open SharedOpeningProgram (Hardware Program)
open CircuitAdaptiveSource.Source (initialLaw initialPost)
open CanonicalCircuit (OWF)
open MachineNP (IsNP)
open PrintedCircuit.Static

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
set_option maxRecDepth 3100

variable {R : Relation} (N : Hardware)

example (n : ℕ) : (Boot.call N n).rawWord = (SharedOpeningProgram.sourcePhysical N n).word :=
  Boot.raw N n

example (n : ℕ) (i : Boot.Outcome N n) :
    initialLaw (Boot.start N n) i = (Boot.source N).law n (Boot.index N n i) ∧
    initialPost (Boot.start N n) i = (Boot.source N).posterior n (Boot.index N n i) :=
  ⟨Boot.mass N n i,Boot.posterior N n i⟩

example (R : Relation) : (machine N).FalseOnly R ↔ (Boot.source N).FalseOnly R :=
  Boot.false_iff N R

example : ∃ A : Origin, A.data = Boot.data N ∧ A.experiment = Origin.finite N ∧
    ∀ R, A.FalseOnly R ↔ (machine N).FalseOnly R := by
  obtain ⟨A,h,t,g,_⟩ := Origin.from_finite N
  exact ⟨A,h,t,g⟩

example (A : Origin) (e : A.experiment = Origin.finite N)
    (h : (machine N).FalseOnly R) (n : ℕ) :
    (A.generate n ((Origin.promise e R).mpr h)).law = ((machine N).generate h n).law :=
  Origin.samples e _ h n

example (T : ℕ → PMF (Message × Workspace)) :
    (∃ A : Origin, A.experiment = T) ↔ ∃ N : Hardware, Origin.finite N = T :=
  (Origin.experiments_iff T).symm

example (T : ℕ → PMF (FalseSample R)) :
    (∃ (N : Hardware) (h : (machine N).FalseOnly R),
      (fun n => ((machine N).generate h n).law) = T) ↔
      ∃ (A : Origin) (a : A.FalseOnly R), (fun n => (A.generate n a).law) = T :=
  Origin.false_samples_iff R T

example (T : Strategy R) :
    (∃ A : Prepared R, A.strategy = T) ↔ ∃ M : Program R, graphStrategy R M = T :=
  (Prepared.strategy_iff T).symm

example (M : Program R) :
    ∃ A : Prepared R, A.first.data = Boot.data M.toHardware ∧
      A.strategy.generate = (graphStrategy R M).generate := by
  obtain ⟨A,h,e,_⟩ := Prepared.histories M
  exact ⟨A,h,e⟩

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

example : Sources := (CircuitTheorems.commitments_and_zk h).sources

example (r : IsNP R) :
    ∃ D : UniformDirectedCompiler.Compiler R, ∀ A : Prepared R,
      Negligible (fun n => CircuitModel.falseExperiment D.toBinary.toReduction
        (ProtocolConstructionEndpoint.protocol h.secure) A.strategy n true) ∧
      ∃ B : Panel A.first.circuit, A.first.Cost B := by
  obtain ⟨D,a⟩ := (CircuitTheorems.commitments_and_zk h).soundness_with_preparation r
  exact ⟨D,fun A => ⟨(a A).1,(a A).2.1⟩⟩

end OwfCommit.StatementGeneratorsChecks
