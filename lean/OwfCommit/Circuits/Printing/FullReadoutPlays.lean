import OwfCommit.Circuits.Printing.Mask
import OwfCommit.Circuits.Printing.Extend
import OwfCommit.Circuits.Printing.JourneyWidth
import OwfCommit.Circuits.Printing.Journey
import OwfCommit.Circuits.Printing.SameGames
import OwfCommit.Circuits.Printing.FullReadoutTrace

/-!
# Exact simulation through every prefix of the graph experiment

The finite implementation may depend on the reduction and commitment
protocol. It is fixed before the security parameter, source outcome and
challenges. It preserves the distribution of paths for each supported sample
through the prescribed number of repetitions.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open ArgumentReduction RelationExecution
open CircuitModel (Strategy graphStrategy falseExperiment)
open CircuitAdaptiveGraph (paths)
open private OwfCommit.CircuitAdaptiveGraph.mixture from OwfCommit.Circuits.Adaptive.GraphCongr
open SharedOpeningProgram (Program)
open WordAlgorithmGrowth (Poly)
open SequentialSoundness (logSquaredRounds)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000
set_option maxRecDepth 3400

variable {K : ReductionModel} {R : Relation}
  (D : WitnessPreservingReduction K R) (P : BitProtocol)

/--
For fixed `D` and `P`, the joint initial distributions agree. Starting
from each supported sample, the distributions of histories agree through
every prefix of at most `logSquaredRounds n` repetitions.
-/
structure SamePlay (A B : Strategy R) : Prop where
  generated : A.generate = B.generate
  path : ∀ n, ∀ z ∈ (A.generate n).support, ∀ k, k ≤ logSquaredRounds n →
    paths D P A n z k = paths D P B n z k

theorem SameGames.play {A B : Strategy R} (h : SameGames A B) : SamePlay D P A B :=
  ⟨h.generated,fun n z hz k _ => h.path D P n z hz k⟩

namespace SamePlay
variable {D : WitnessPreservingReduction K R} {P : BitProtocol}
    {A B C : Strategy R} (h : SamePlay D P A B)
include h

theorem symm : SamePlay D P B A := by
  refine ⟨h.generated.symm,?_⟩
  intro n z hz k hk
  rw [← h.generated] at hz
  exact (h.path n z hz k hk).symm

theorem trans (g : SamePlay D P B C) : SamePlay D P A C := by
  refine ⟨h.generated.trans g.generated,?_⟩
  intro n z hz k hk
  apply (h.path n z hz k hk).trans
  rw [h.generated] at hz
  exact g.path n z hz k hk

theorem history (n k : ℕ) (hk : k ≤ logSquaredRounds n) :
    CircuitFreshGraph.Prover.history D P A n k =
      CircuitFreshGraph.Prover.history D P B n k := by
  rw [CircuitFreshGraph.Prover.history,CircuitFreshGraph.Prover.history,
    ← h.generated,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport (A.generate n))
  funext z hz
  rw [h.path n z hz k hk]

theorem experiment : falseExperiment D P A = falseExperiment D P B := by
  funext n
  rw [OwfCommit.CircuitAdaptiveGraph.mixture,OwfCommit.CircuitAdaptiveGraph.mixture,← h.generated,
    ← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport (A.generate n))
  funext z hz
  rw [h.path n z hz _ le_rfl]

end SamePlay

namespace Station

variable (A : Station R) {U : ℕ → ℕ}

def replace (T : Box A.first.data) : Station R := ⟨A.first,A.only,T⟩

/--
Choose a polynomial window covering every request reached in the
experiment. A bounded reader with that window reproduces the full reader
on all relevant paths.
-/
theorem widen (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U) :
    ∃ V L, Poly id V ∧ Responses P V ∧ SizeBound A.later V ∧
      Poly id L ∧ A.RequestBound D P V L ∧ ∃ T : Box A.first.data,
        A.later.Compares T L ∧ SamePlay D P A.full (A.replace T).strategy := by
  obtain ⟨V,v,a,s⟩ := common_bound A.later u r
  obtain ⟨L,l,b⟩ := A.request_bound D P V p v
  obtain ⟨T,g⟩ := A.later.extend l
  exact ⟨V,L,v,a,s,l,b,T,g,rfl,(A.journey D P T V L a s b g.first g.run).1⟩

/--
For fixed `D` and `P`, construct one finite prover that matches the full
reader throughout the experiment.
-/
theorem finite_of_full_reader (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U) :
    ∃ M : Program R, SamePlay D P A.full (graphStrategy R M) := by
  obtain ⟨_,_,_,_,_,_,_,T,_,h⟩ := A.widen D P p u r
  obtain ⟨M,g⟩ := (A.replace T).lower
  exact ⟨M,h.trans (g.play D P)⟩

/--
Compile a finite prover into reusable circuits with full readout. This
direction preserves all reductions, protocols and repetition counts with
the same initialization distribution.
-/
theorem full_reader_of_finite (M : Program R) :
    ∃ B : Station R, B.first.data = Boot.data M.toHardware ∧
      B.first.experiment = Origin.finite M.toHardware ∧
      SameGames B.full (graphStrategy R M) := by
  obtain ⟨B,e,s,_,g⟩ := raise M
  exact ⟨B.mask,e,s,g⟩

theorem full_histories (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U)
    (T : Strategy R) :
    (∃ M : Program R, SamePlay D P (graphStrategy R M) T) ↔
      ∃ B : Station R, SamePlay D P B.full T := by
  constructor
  · rintro ⟨M,e⟩
    obtain ⟨B,_,_,h⟩ := full_reader_of_finite M
    exact ⟨B,(h.play D P).trans e⟩
  · rintro ⟨B,e⟩
    obtain ⟨M,h⟩ := B.finite_of_full_reader D P p u r
    exact ⟨M,h.symm.trans e⟩

theorem full_experiments (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U)
    (t : ℕ → PMF Bool) :
    (∃ M : Program R, falseExperiment D P (graphStrategy R M) = t) ↔
      ∃ B : Station R, (fullGames R).experiment D P B = t := by
  constructor
  · rintro ⟨M,rfl⟩
    obtain ⟨B,_,_,h⟩ := full_reader_of_finite M
    exact ⟨B,h.experiment D P⟩
  · rintro ⟨B,rfl⟩
    obtain ⟨M,h⟩ := B.finite_of_full_reader D P p u r
    exact ⟨M,h.experiment.symm⟩

/--
Soundness against finite provers is equivalent to soundness against
reusable circuits with a separate measurement record, for the specified
reduction and protocol.
-/
theorem full_sound_iff (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U) :
    (∀ M : Program R, Negligible (fun n => falseExperiment D P (graphStrategy R M) n true)) ↔
      ∀ B : Station R, Negligible (fun n => (fullGames R).experiment D P B n true) := by
  constructor
  · intro h B
    obtain ⟨M,e⟩ := (full_experiments D P p u r _).mpr ⟨B,rfl⟩
    rw [← e]
    exact h M
  · intro h M
    obtain ⟨B,e⟩ := (full_experiments D P p u r _).mp ⟨M,rfl⟩
    rw [← e]
    exact h B

end Station
end
end OwfCommit.PrintedCircuit.Static.Window
