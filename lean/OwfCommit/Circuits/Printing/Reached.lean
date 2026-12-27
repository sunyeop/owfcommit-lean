import OwfCommit.Circuits.Printing.Station

/-!
# Every finite graph prover admits a once-per-size printed pair

The measurement that chooses the false statement also chooses the
input state at the next step. Subsequent measurement outcomes need
only match on their supported width. The printout does not depend on
the graph, initial outcome, repetition number or public stopping point.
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

theorem lift (N : Hardware) (h : (machine N).FalseOnly R) :
    ∃ A : Station R, A.first.data = Boot.data N ∧ A.first.experiment = Origin.finite N ∧
      A.later.Realizes N .graph ∧ SameGames A.strategy ((machine N).strategy h) := by
  obtain ⟨F,e,s,b,t⟩ := Origin.from_finite N
  have a := (b R).mpr h
  obtain ⟨B,g⟩ := realize N .graph F.data_width
  let A : Station R := ⟨F,a,B⟩
  refine ⟨A,e,s,g,funext (t R a h),?_⟩
  intro K D P n z hz k
  apply paths_eq
  · exact g.first n _
  · rw [A.memory n z hz]
    apply moves_eq
    · intro j u earlier v c ρ
      let w := (Query.send n ⟨z.statement,D.target n z.statement,j,earlier,c,2^F.data n⟩ u v).encode
      change (B.act n (2^F.data n) w).run ρ = _
      rw [Box.at_width]
      exact (g.graph n w ρ).symm
    · intro j v d c ρ
      let w := (Query.answer n ⟨z.statement,D.target n z.statement,j,v,c,2^F.data n⟩ d).encode
      change (B.act n (2^F.data n) w).run ρ = _
      rw [Box.at_width]
      exact (g.graph n w ρ).symm

theorem raise (M : Program R) :
    ∃ A : Station R, A.first.data = Boot.data M.toHardware ∧
      A.first.experiment = Origin.finite M.toHardware ∧
      A.later.Realizes M.toHardware .graph ∧ SameGames A.strategy (graphStrategy R M) := by
  let h := (machine_false M.toHardware R).mpr M.falseOnSupport
  obtain ⟨A,e,s,r,g⟩ := lift M.toHardware h
  rw [strategy_eq M.toHardware h] at g
  exact ⟨A,e,s,r,g⟩

end
end OwfCommit.PrintedCircuit.Static.Window.Station
