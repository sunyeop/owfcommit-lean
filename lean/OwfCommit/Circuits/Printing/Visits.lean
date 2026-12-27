import OwfCommit.Circuits.Printing.Station

/-!
# The same generator, memory and report at each prefix

The change of measurement address is local to a call. We first compare
the public start and the transition law on the supported private width.
The resulting equality applies to every reduction, protocol and prefix.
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

variable (A : Station R)

theorem install_same : SameGames A.strategy A.install.strategy := by
  refine ⟨A.generated,?_⟩
  intro K D P n z hz k
  apply paths_eq
  · exact (Box.install_first A.first A.later .graph n
      (Query.start n ⟨z.statement,D.target n z.statement,0,fun _ => [],[],0⟩).encode rfl).symm
  · rw [A.memory n z hz]
    apply moves_eq
    · intro j e earlier t c ρ
      let w := (Query.send n ⟨z.statement,D.target n z.statement,j,earlier,c,2^A.first.data n⟩ e t).encode
      change (A.later.act n _ w).run ρ =
        (CircuitFreshGraph.act A.install.later n (2^A.install.later.data n) w).run ρ
      rw [Box.at_width,CircuitFreshGraph.at_width]
      exact Box.graph_run A.first A.later n w (by change [true,false] ≠ [false,false]; decide)
        rfl (Nat.succ_le_succ (Nat.succ_pos _)) ρ
    · intro j t b c ρ
      let w := (Query.answer n ⟨z.statement,D.target n z.statement,j,t,c,2^A.first.data n⟩ b).encode
      change (A.later.act n _ w).run ρ =
        (CircuitFreshGraph.act A.install.later n (2^A.install.later.data n) w).run ρ
      rw [Box.at_width,CircuitFreshGraph.at_width]
      exact Box.graph_run A.first A.later n w (by change [true,true] ≠ [false,false]; decide)
        rfl (Nat.succ_le_succ (Nat.succ_pos _)) ρ

theorem target : SameGames A.strategy A.install.target.strategy :=
  A.install_same.trans ⟨A.install.generated_eq.symm,
    fun D P => A.install.target_paths D P⟩

theorem experiment {K : ReductionModel} (D : WitnessPreservingReduction K R) (P : BitProtocol) :
    (games R).experiment D P A = (CircuitFreshGraph.runs R).experiment D P A.install :=
  A.install_same.experiment D P

theorem lower : ∃ M : Program R, SameGames A.strategy (graphStrategy R M) := by
  obtain ⟨M,h⟩ := (Device.false_strategy_iff A.install.target.strategy).mp
    ⟨A.install.target,rfl⟩
  exact ⟨M,by rw [h]; exact A.target⟩

end
end OwfCommit.PrintedCircuit.Static.Window.Station
