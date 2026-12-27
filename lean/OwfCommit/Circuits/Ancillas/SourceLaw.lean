import OwfCommit.Circuits.Ancillas.SourceInstalled
import OwfCommit.Circuits.Adaptive.SourceLaw

/-!
# A source with fresh qubits followed by an unchanged graph strategy

A graph request first uses the original observer to initialize classical
control. Every send or answer is evaluated on the preserved private
register. A measurement suffix cannot change the request's phase.
-/
namespace OwfCommit.CircuitFreshSource.Source

open ArgumentReduction RelationExecution ClassicalInteraction
open CircuitModel (Interface Strategy Frame falseExperiment)
open SharedOpeningProgram (Query)
open private OwfCommit.CircuitAdaptiveSource.Source.Installed.later_tag
  from OwfCommit.Circuits.Adaptive.SourceLaw

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000
set_option maxRecDepth 2500

variable {R : Relation}

def strategy (A : Source) (h : A.FalseOnly R) (B : Interface) : Strategy R where
  generate n := (A.generate h n).law
  start n x G := B.read n (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  moves _ n x G d := {
    send j e earlier t c := B.act n d (Query.send n ⟨x,G,j,earlier,c,d⟩ e t).encode
    answer j t b c := B.act n d (Query.answer n ⟨x,G,j,t,c,d⟩ b).encode }

namespace Installed

variable {A : Source} {B I : Interface} (H : A.Installed B I)
include H

theorem act (n d : ℕ) (w : Message) (hw : Frame n w) (flag : w.take 1 = [true]) :
    I.act n d w = B.act n d w := by
  have e : I.select n d w = B.select n d w := by
    unfold Interface.select
    rw [H.gate n d w hw flag]
  rw [Interface.act,e,Interface.act]
  unfold Interface.actOn
  congr 1
  funext i
  simp only [Interface.result,H.later n _ (hw.append _)
    (OwfCommit.CircuitAdaptiveSource.Source.Installed.later_tag flag _)]

theorem strategy_eq (h : A.FalseOnly R) (i : I.FalseOnly R) :
    I.strategy i = A.strategy h B := by
  unfold Interface.strategy Source.strategy
  congr 1
  · exact funext (H.law h i)
  · funext n x G
    exact H.later _ _ (Frame.start _ _) (by change [false,true] ≠ [false,false]; decide)
  · funext P n x G d
    congr 1
    · funext j e earlier t c
      exact H.act _ _ _ (Frame.send _ _ _ _) rfl
    · funext j t c bit
      exact H.act _ _ _ (Frame.answer _ _ _) rfl

theorem strategy (h : A.FalseOnly R) :
    I.strategy ((H.false_iff R).mp h) = A.strategy h B := H.strategy_eq h _

theorem experiment {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (h : A.FalseOnly R) :
    falseExperiment D P (I.strategy ((H.false_iff R).mp h)) =
      falseExperiment D P (A.strategy h B) := by
  rw [H.strategy h]

end Installed
end
end OwfCommit.CircuitFreshSource.Source
