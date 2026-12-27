import OwfCommit.Circuits.Ancillas.GraphInstall
import OwfCommit.Circuits.Ancillas.SourceProver

/-!
# Compiling the entire graph experiment with temporary registers

The source fixes a statement and retained quantum state jointly. At
every supported sample, the continuations agree at the actual memory
width. They have the same distribution of abort or surviving state at
every prefix, including prefixes shorter than the prescribed interaction.
-/
namespace OwfCommit.CircuitFreshGraph

open ArgumentReduction RelationExecution
open CircuitModel (Interface Strategy Frame falseExperiment)
open FrontierCircuit (Device)
open CircuitContinuation (Equivalent Report)
open CircuitDefer (selected)
open ClassicalInteraction (JointOperator)
open CircuitAdaptiveGraph (paths Memory paths_eq moves_eq experiment_of_paths)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000
set_option maxRecDepth 2800

variable {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (P : BitProtocol)

namespace Prover

variable (A : Prover R)

def device : Device := (install A.later).choose

theorem installed : Installed A.later A.device.denote := (install A.later).choose_spec

def reduced : CircuitFreshSource.Prover R :=
  ⟨A.source,A.falseOnly,A.device⟩

def target : Device.FalseProver R := A.reduced.target

/--
Installation preserves and reflects the requirement that every supported
statement is false.
-/
theorem supported : A.source.FalseOnly R ↔ A.target.device.denote.FalseOnly R :=
  A.reduced.supported

theorem generated_eq : A.target.strategy.generate = A.strategy.generate := by
  change A.reduced.target.strategy.generate = _
  rw [A.reduced.same]
  rfl

/-- The source dispatcher leaves every framed move untouched. Thus even on
a joint input with an arbitrary reference, the final installed device can
replace the source move before a continuation. -/
theorem target_move (n : ℕ) (w : Message) (f : Frame n w) (flag : w.take 1 = [true]) :
    Equivalent (act A.later n (2^A.later.data n) w)
      (A.target.device.denote.act n (2^A.later.data n) w) := by
  have e : A.target.device.denote.act n (2^A.later.data n) w =
      A.device.denote.act n (2^A.later.data n) w :=
    A.reduced.installed.act n _ w f flag
  rw [e]
  intro r
  exact A.installed.equivalent n w f flag

theorem target_selection (n : ℕ) (w : Message) (f : Frame n w) (flag : w.take 1 = [true])
    (test : Report → Bool) {r : ℕ} (σ : JointOperator (2^A.later.data n) r) :
    selected (act A.later n (2^A.later.data n) w) test σ =
      selected (A.target.device.denote.act n (2^A.later.data n) w) test σ :=
  CircuitContinuation.Equivalent.selected (A.target_move n w f flag) test σ

theorem installed_paths (I : Interface) (H : Installed A.later I)
    (n : ℕ) (y : FalseSample R) (hy : y ∈ (A.strategy.generate n).support) (k : ℕ) :
    paths D P A.strategy n y k =
      paths D P (A.source.strategy A.falseOnly I) n y k := by
  apply paths_eq
  · exact (H.start n _ (Frame.start _ _) rfl).symm
  · rw [A.dimension n y hy]
    apply moves_eq
    · intro j e earlier t c ρ
      exact (H.run n _ (Frame.send _ _ _ _) rfl ρ).symm
    · intro j t b c ρ
      exact (H.run n _ (Frame.answer _ _ _) rfl ρ).symm

theorem exact (I : Interface) (H : Installed A.later I) :
    falseExperiment D P A.strategy =
      falseExperiment D P (A.source.strategy A.falseOnly I) :=
  experiment_of_paths D P _ _ rfl (A.installed_paths D P I H)

theorem target_paths (n : ℕ) (y : FalseSample R)
    (hy : y ∈ (A.strategy.generate n).support) (k : ℕ) :
    paths D P A.strategy n y k = paths D P A.target.strategy n y k := by
  rw [target,A.reduced.same]
  exact A.installed_paths D P _ A.installed n y hy k

/-- Keep the sample itself in the law, including its original private
workspace. A failed prefix retains the sample and a missing final state. -/
def history (B : Strategy R) (n k : ℕ) : PMF (FalseSample R × Option Memory) :=
  (B.generate n).bind fun y => (paths D P B n y k).map fun t => (y,t)

/--
For each prefix, installation preserves the joint distribution of the
initial sample and the surviving memory or abort outcome.
-/
theorem history_eq (n k : ℕ) :
    history D P A.strategy n k = history D P A.target.strategy n k := by
  rw [history,history,A.generated_eq,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport (A.strategy.generate n))
  funext y hy
  rw [A.target_paths D P n y hy k]

/--
The source prover and its device implementation have identical acceptance
distributions.
-/
theorem experiment :
    (runs R).experiment D P A = (Device.runs R).experiment D P A.target :=
  (A.exact D P _ A.installed).trans (A.reduced.experiment D P)

/-- One finite program realizes all sizes and all prefixes independently
of the choice of graph reduction and protocol. -/
theorem program :
    ∃ M : SharedOpeningProgram.Program R,
      (CircuitModel.graphStrategy R M).generate = A.strategy.generate ∧
      ∀ {J : ReductionModel} (E : WitnessPreservingReduction J R) (T : BitProtocol),
        (∀ n k, history E T A.strategy n k =
          history E T (CircuitModel.graphStrategy R M) n k) ∧
        (runs R).experiment E T A = falseExperiment E T (CircuitModel.graphStrategy R M) := by
  obtain ⟨M,h⟩ := (Device.false_strategy_iff A.target.strategy).mp ⟨A.target,rfl⟩
  refine ⟨M,by rw [h]; exact A.generated_eq,?_⟩
  intro J E T
  rw [h]
  exact ⟨A.history_eq E T,(A.experiment E T).trans (Device.runs_eq E T A.target)⟩

end Prover
end
end OwfCommit.CircuitFreshGraph
