import OwfCommit.Circuits.GateLists.NandCompiler

/-!
# The graph prover with arbitrary unary-uniform NAND control

There is no requirement that the chosen arrays come from a stack
computation. Equality holds for the strategies themselves, including
their false-instance sources, initial classical state, and all actions.
-/
namespace OwfCommit.CircuitModel

open ArgumentReduction RelationExecution
open SharedOpeningProgram (Program)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2400

structure NandProver (R : Relation) where
  network : Network
  falseOnly : network.denote.FalseOnly R

variable {R : Relation} {K : ReductionModel}

namespace NandProver

def strategy (A : NandProver R) : Strategy R :=
  A.network.denote.strategy A.falseOnly

theorem lower (A : NandProver R) :
    ∃ M : Program R, A.strategy = graphStrategy R M := by
  obtain ⟨B,h⟩ := A.network.compile_graph
  have g := h.false_imp A.falseOnly
  exact ⟨asProgram B g,(h.strategy A.falseOnly g).trans (strategy_eq B g)⟩

theorem raise (M : Program R) :
    ∃ A : NandProver R, A.strategy = graphStrategy R M := by
  have f : (machine M.toHardware).FalseOnly R :=
    (machine_false M.toHardware R).mpr M.falseOnSupport
  have e := Network.hardware_eq M.toHardware
  have a : (Network.ofHardware M.toHardware).denote.FalseOnly R := e.symm ▸ f
  refine ⟨⟨Network.ofHardware M.toHardware,a⟩,?_⟩
  exact (strategy_congr e a f).trans (strategy_eq M.toHardware f)

theorem strategy_iff (T : Strategy R) :
    (∃ A : NandProver R, A.strategy = T) ↔ ∃ M : Program R, graphStrategy R M = T := by
  constructor
  · rintro ⟨A,rfl⟩
    obtain ⟨M,h⟩ := A.lower
    exact ⟨M,h.symm⟩
  · rintro ⟨M,rfl⟩
    exact raise M

def runs (R : Relation) : FalseRuns R :=
  (family (strategy (R := R))).machines.falseRuns WireSoundness.verifier

variable (D : WitnessPreservingReduction K R) (P : BitProtocol)
  {Hist : ℕ → Type} (codec : ∀ n, CompactOpening.Codec (Hist n))

local notation "stack" => CompactGraph.falseRuns codec (installed R).machines WireSoundness.verifier

theorem runs_eq (A : NandProver R) :
    (runs R).experiment D P A = falseExperiment D P A.strategy := rfl

theorem program_eq (M : Program R) :
    (stack).experiment D P M = falseExperiment D P (graphStrategy R M) := by
  have f := (machine_false M.toHardware R).mpr M.falseOnSupport
  have e := false_experiment_eq D P codec M.toHardware f
  rw [strategy_eq] at e
  exact e.symm

/-- One compiler works for every size. There is no separate nonuniform
choice of circuit, source, or false statement at each security parameter. -/
theorem experiments (p : ℕ → PMF Bool) :
    (∃ A : NandProver R, (runs R).experiment D P A = p) ↔
    ∃ M : Program R, (stack).experiment D P M = p := by
  constructor
  · rintro ⟨A,rfl⟩
    obtain ⟨M,e⟩ := A.lower
    exact ⟨M,by rw [program_eq D P codec,runs_eq,← e]⟩
  · rintro ⟨M,rfl⟩
    obtain ⟨A,e⟩ := raise M
    exact ⟨A,by rw [program_eq D P codec,runs_eq,e]⟩

theorem sound_iff :
    (∀ A : NandProver R, Negligible (fun n => (runs R).experiment D P A n true)) ↔
    (∀ M : Program R, Negligible (fun n => (stack).experiment D P M n true)) := by
  constructor
  · intro h M
    obtain ⟨A,e⟩ := (experiments D P codec _).mpr ⟨M,rfl⟩
    rw [← e]
    exact h A
  · intro h A
    obtain ⟨M,e⟩ := (experiments D P codec _).mp ⟨A,rfl⟩
    rw [← e]
    exact h M

end NandProver
end
end OwfCommit.CircuitModel
