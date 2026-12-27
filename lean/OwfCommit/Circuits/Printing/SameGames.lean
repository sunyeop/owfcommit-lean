import OwfCommit.Circuits.Printing.Visits
import OwfCommit.Circuits.Printing.Reached

/-!
# Exactly the same false-statement games

The equivalence is observational. The generated statement and state
are part of the observations. A finite or fixed implementation is
chosen once before the reduction, the protocol and the prefix.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Station

open ArgumentReduction RelationExecution ProverInstruments
open CircuitModel (Strategy machine Interface graphStrategy falseExperiment
  machine_false strategy_eq)
open CircuitAdaptiveGraph (paths paths_eq moves_eq)
open SharedOpeningProgram (Hardware Program Query)
open WordAlgorithmGrowth (Poly)
open FrontierCircuit (Device)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000
set_option maxRecDepth 3300

variable {R : Relation}


theorem histories (T : Strategy R) :
    (∃ M : Program R, SameGames (graphStrategy R M) T) ↔
      ∃ A : Station R, SameGames A.strategy T := by
  constructor
  · rintro ⟨M,e⟩
    obtain ⟨A,_,_,_,h⟩ := raise M
    exact ⟨A,h.trans e⟩
  · rintro ⟨A,e⟩
    obtain ⟨M,h⟩ := A.lower
    exact ⟨M,h.symm.trans e⟩

variable {K : ReductionModel} (D : WitnessPreservingReduction K R) (P : BitProtocol)

theorem experiments (p : ℕ → PMF Bool) :
    (∃ M : Program R, falseExperiment D P (graphStrategy R M) = p) ↔
      ∃ A : Station R, (games R).experiment D P A = p := by
  constructor
  · rintro ⟨M,rfl⟩
    obtain ⟨A,_,_,_,h⟩ := raise M
    exact ⟨A,h.experiment D P⟩
  · rintro ⟨A,rfl⟩
    obtain ⟨M,h⟩ := A.lower
    exact ⟨M,(h.experiment D P).symm⟩

theorem sound_iff :
    (∀ M : Program R, Negligible (fun n => falseExperiment D P (graphStrategy R M) n true)) ↔
      ∀ A : Station R, Negligible (fun n => (games R).experiment D P A n true) := by
  constructor
  · intro h A
    obtain ⟨M,e⟩ := (experiments D P _).mpr ⟨A,rfl⟩
    rw [← e]
    exact h M
  · intro h M
    obtain ⟨A,e⟩ := (experiments D P _).mp ⟨M,rfl⟩
    rw [← e]
    exact h A

end
end OwfCommit.PrintedCircuit.Static.Window.Station
