import OwfCommit.Circuits.Adaptive.SourceLawInstalled

/-!
# An adaptive generator followed by the original graph interaction

Only the source phase is replaced. For all later requests, including
measurement bits appended to a gate request, the installed interface
implements the original continuation. Equality holds for the entire
strategy and hence for the false-instance experiment at every size.
-/
namespace OwfCommit.CircuitAdaptiveSource.Source

open ArgumentReduction RelationExecution ClassicalInteraction
open CircuitModel (Interface Strategy Frame falseExperiment machine installed asProgram)
open SharedOpeningProgram (Query Hardware)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

variable {R : Relation}

def strategy (A : Source) (h : A.FalseOnly R) (B : Interface) : Strategy R where
  generate n := (A.generate h n).law
  start n x G := B.read n (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  moves _ n x G d := {
    send j e earlier t c := B.act n d (Query.send n ⟨x,G,j,earlier,c,d⟩ e t).encode
    answer j t b c := B.act n d (Query.answer n ⟨x,G,j,t,c,d⟩ b).encode }

namespace Installed

variable {A : Source} {B I : Interface}

private theorem later_tag {w : Message} (flag : w.take 1 = [true]) (v : Message) :
    (w ++ v).take 2 ≠ [false,false] := by
  cases w with
  | nil => cases flag
  | cons bit rest =>
    have e : bit = true := by simpa using flag
    subst bit
    simp

variable (H : A.Installed B I)
include H

theorem act (n d : ℕ) (w : Message) (hw : Frame n w) (flag : w.take 1 = [true]) :
    I.act n d w = B.act n d w := by
  have eq : I.select n d w = B.select n d w := by
    unfold Interface.select
    rw [H.gate n d w hw flag]
  rw [Interface.act,eq,Interface.act]
  unfold Interface.actOn
  congr 1
  funext i
  simp only [Interface.result,H.later n _ (hw.append _) (later_tag flag _)]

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
    I.strategy ((H.false_iff R).mp h) = A.strategy h B :=
  H.strategy_eq h _

theorem experiment {K : ReductionModel} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (h : A.FalseOnly R) :
    falseExperiment D P (I.strategy ((H.false_iff R).mp h)) =
      falseExperiment D P (A.strategy h B) := by
  rw [H.strategy h]

omit H in
theorem compact {M : Hardware} (inst : A.Installed B (machine M))
    {K : ReductionModel} (D : WitnessPreservingReduction K R) (P : BitProtocol)
    {Hist : ℕ → Type} (codec : ∀ n, CompactOpening.Codec (Hist n)) (h : A.FalseOnly R) :
    falseExperiment D P (A.strategy h B) =
      (CompactGraph.falseRuns codec (installed R).machines WireSoundness.verifier).experiment
        D P (asProgram M ((inst.false_iff R).mp h)) := by
  rw [← inst.strategy h]
  exact CircuitModel.false_experiment_eq D P codec M _

end Installed
end
end OwfCommit.CircuitAdaptiveSource.Source
