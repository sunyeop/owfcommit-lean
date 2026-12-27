import OwfCommit.Circuits.Printing.Bridge
import OwfCommit.Circuits.Ancillas.SourceProver

/-!
# Comparing the initial experiments without any language promise

The two sides produce joint laws of a classical statement and a normalized
private workspace. Falsity for every supported outcome is equivalent to a
property of this joint law. Thus no choice of relation is used in testing
equality, and every relation is covered by the same comparison.
-/
namespace OwfCommit.PrintedCircuit.Static.Origin

open ArgumentReduction RelationExecution ClassicalInteraction SourceStopExecution
open CircuitModel (machine)
open CircuitAdaptiveSource.Source (initialJoint workspace interface_joint)
open CircuitFreshSource (Source)
open SharedOpeningProgram (Hardware)
open SharedOpening (blankState)
open private OwfCommit.CircuitAdaptiveSource.Source.law_inj
  from OwfCommit.Circuits.Adaptive.SourceLawInstalled

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
set_option maxRecDepth 3400

abbrev Samples := ℕ → PMF (Message × Workspace)

def experiment (A : Origin) : Samples := fun n =>
  let G := A.sample n
  (Quantum.law G.instrument (blankState 0)).map fun i =>
    (NPGenerator.statement (G.report i),workspace (Quantum.posterior G.instrument (blankState 0) i))

def finite (M : Hardware) : Samples :=
  fun n => initialJoint (machine M) n ((machine M).source n)

theorem experiment_eq (A : Origin) (n : ℕ) : A.experiment n = A.install.joint n := by
  dsimp only [experiment]
  rw [sample_eq,Source.joint]
  apply congrArg (fun f => (A.install.law n).map f)
  funext i
  exact Prod.ext (A.install.report_eq n i) rfl

theorem support_iff (A : Origin) (R : Relation) :
    A.FalseOnly R ↔ ∀ n, ∀ z ∈ (A.experiment n).support, ¬ HasWitness R z.1 := by
  simp only [experiment_eq,A.false_iff]
  exact A.install.false_iff_joint R

theorem finite_iff (M : Hardware) (R : Relation) :
    (machine M).FalseOnly R ↔ ∀ n, ∀ z ∈ (finite M n).support, ¬ HasWitness R z.1 := by
  constructor
  · intro h n z e
    rw [finite,initialJoint,PMF.mem_support_map_iff] at e
    obtain ⟨i,a,rfl⟩ := e
    exact h n i a
  · intro h n i e
    let A := machine M
    let z := (A.read n (A.sourceInput n i),
      workspace (CircuitAdaptiveSource.Source.initialPost (A.source n) i))
    apply h n z
    rw [finite,initialJoint,PMF.mem_support_map_iff]
    exact ⟨i,e,rfl⟩

theorem promise {M : Hardware} {A : Origin} (h : A.experiment = finite M) (R : Relation) :
    A.FalseOnly R ↔ (machine M).FalseOnly R := by
  rw [A.support_iff,finite_iff,h]

theorem samples {M : Hardware} {A : Origin} (h : A.experiment = finite M) {R : Relation}
    (a : A.FalseOnly R) (b : (machine M).FalseOnly R) (n : ℕ) :
    (A.generate n a).law = ((machine M).generate b n).law := by
  apply OwfCommit.CircuitAdaptiveSource.Source.law_inj
  exact (A.joint n a).trans ((A.experiment_eq n).symm.trans
    ((congrFun h n).trans (interface_joint b n).symm))

theorem to_finite (A : Origin) : ∃ M : Hardware, A.experiment = finite M := by
  obtain ⟨U,O⟩ := (FreshAncilla.generated_iff parsed_source.fits).mp A.install.generated
  obtain ⟨N,_⟩ := FreshAncilla.compile_uniform U parsed_source.fits O
  obtain ⟨M,q⟩ := A.install.install (CircuitModel.Network.ofHardware N)
  refine ⟨M,funext fun n => ?_⟩
  rw [A.experiment_eq]
  exact (q.joint_eq n).symm

end
end OwfCommit.PrintedCircuit.Static.Origin
