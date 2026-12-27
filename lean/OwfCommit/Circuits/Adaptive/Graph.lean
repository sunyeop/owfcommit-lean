import OwfCommit.Circuits.Adaptive.GraphFamily
import OwfCommit.Circuits.Adaptive.GraphReader
import OwfCommit.Circuits.Adaptive.GraphCongr

/-!
# The real graph experiment with measured messages and answers

The continuation compiler uses the dimension reached on the support
of the initial measurement. A single finite device implements the
three forms of later queries.
-/
namespace OwfCommit.CircuitAdaptiveGraph

open CircuitModel (Interface Frame machine Network Strategy falseExperiment)
open CircuitModel.Network (read_output)
open AdaptiveSender (Family)
open SharedOpeningProgram (Hardware Query)
open FrontierCircuit (Device)
open AdaptiveVerifier (views Security)
open InputSizedVerifier (native)
open SZKApproximateRepeats (RoundFamily)
open ArgumentReduction RelationExecution ArgumentTheorem

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000
set_option maxRecDepth 2700

theorem install (A : Family) : ∃ B : Device, Installed A B.denote := by
  obtain ⟨G,hg⟩ := printer A
  obtain ⟨O,start,observe⟩ := reader A
  let M : Hardware := ⟨G,O⟩
  refine ⟨Device.ofNetwork (Network.ofHardware M),?_⟩
  rw [Device.hardware]
  refine ⟨fun n w F => emitted A (M := M) (hg n w F),
    fun n w F e => read_output (M := M) (start n w F e),?_⟩
  intro n w F flag h
  have e : (w ++ List.ofFn h).take 1 = [true] := by
    cases w with
    | nil => cases flag
    | cons x xs => exact flag
  exact read_output (M := M) (observe n _ (F.append _) e)

variable {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (P : BitProtocol)

namespace Prover

variable (A : Prover R)

def device : Device := (install A.later).choose

theorem installed : Installed A.later A.device.denote := (install A.later).choose_spec

def reduced : CircuitAdaptiveSource.Prover R :=
  ⟨A.source,A.falseOnly,A.device⟩

def target : Device.FalseProver R := A.reduced.target

theorem exact (I : Interface) (H : Installed A.later I) :
    falseExperiment D P A.strategy =
      falseExperiment D P (A.source.strategy A.falseOnly I) := by
  refine congr D P A.strategy (A.source.strategy A.falseOnly I)
    A.later.data rfl ?_ A.dimension ?_ ?_
  · funext n x G
    exact (H.start n _ (Frame.start _ _) rfl).symm
  · intro n x G j e earlier t c ρ
    exact (H.run n _ (Frame.send _ _ _ _) rfl ρ).symm
  · intro n x G j t b c ρ
    exact (H.run n _ (Frame.answer _ _ _) rfl ρ).symm

theorem supported : A.source.FalseOnly R ↔ A.target.device.denote.FalseOnly R :=
  A.reduced.supported

theorem experiment :
    (runs R).experiment D P A = (Device.runs R).experiment D P A.target :=
  (A.exact D P _ A.installed).trans (A.reduced.experiment D P)

end Prover

theorem argument (S : RoundFamily native) (s : Device → Hardware)
    (secured : Security D S s P) : ArgumentSecurity D (runs R) (views D S s) P := by
  refine ⟨secured.games.complete,?_,secured.games.zeroKnowledge⟩
  intro A
  change Prover R at A
  rw [Prover.experiment D P A]
  exact secured.games.sound A.target

end
end OwfCommit.CircuitAdaptiveGraph
