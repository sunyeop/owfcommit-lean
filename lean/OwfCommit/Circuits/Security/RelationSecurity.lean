import OwfCommit.Circuits.Participants.Games
import OwfCommit.Circuits.Participants.Views
import OwfCommit.Circuits.Uniform.Network
import OwfCommit.Circuits.GateLists.NandProver

/-!
# Security of a compiled relation against circuit adversaries

The prover generates a false statement jointly with its private state. A real
verifier executes a circuit chosen before the interaction. The transfer keeps
the verifier's retained output and the reference system in the comparison.
-/
namespace OwfCommit.CircuitModel

open ArgumentReduction RelationExecution ArgumentTheorem
open InputSizedVerifier (native)
open SZKApproximateRepeats (RoundFamily)
open SharedOpeningProgram (Hardware)
open CircuitSimulator (Certified)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native) (P : BitProtocol)

/-- The real interaction uses the chosen verifier circuit. The prover
generates a false statement jointly with its retained private state. -/
def falseRuns (R : Relation) : FalseRuns R :=
  (family (Prover.strategy (R := R))).machines.falseRuns WireSoundness.verifier

theorem falseRuns_eq (B : Prover R) :
    (falseRuns R).experiment D P B = falseExperiment D P B.strategy := rfl

theorem sound_iff : Sound D P ↔
    ∀ B : (falseRuns R).Program, Negligible (fun n => (falseRuns R).experiment D P B n true) :=
  Iff.rfl

/--
Argument security for circuit and NAND provers, retained verifier readouts
and a certified implementation of the simulator.
-/
structure Security : Prop where
  games : ArgumentSecurity D (falseRuns R) (views D S) P
  networks : ArgumentSecurity D (NandProver.runs R) (views D S) P
  readouts : RetainedView.Readouts (R := R) (views D S) P id
  circuit : Certified D (views D S) P id

/--
Transport security and the simulator certificate from compact verifier
programs to circuit views of the same protocol and reduction.
-/
theorem transfer
    (old : ArgumentSecurity D
      (CompactGraph.falseRuns F (installed R).machines WireSoundness.verifier)
      (comparison D F L S) P)
    (h : SourceSimulator.SecureWith (R := R) (comparison D F L S) P id)
    (cert : Certified D (comparison D F L S) P id) : Security D S P := by
  have zk := secure_with D F L S h
  have simulation : (views D S).StatisticalSimulation P R := fun A => ⟨A,zk A⟩
  exact ⟨⟨old.complete,(sound_iff D P).mp (sound D P F old.sound),simulation⟩,
    ⟨old.complete,(NandProver.sound_iff D P F).mpr old.sound,simulation⟩,
    RetainedView.readouts_of_secure_simulator zk,physical_simulator D F L S h cert⟩

/--
Every finite program has a polynomially bounded NAND implementation with
identical behavior, including the behavior of failed calls.
-/
theorem implemented (M : Hardware) :
    ∃ N : Network, WordAlgorithmGrowth.Poly id N.budget ∧
      N.denote = machine M :=
  ⟨Network.ofHardware M,Network.polynomial _,Network.hardware_eq M⟩

/--
Precompute a circuit controller's NAND wiring without changing its
interface or exceeding a polynomial resource bound.
-/
theorem precomputed (A : Controller) :
    ∃ N : Network, WordAlgorithmGrowth.Poly id N.budget ∧
      N.denote = A.denote :=
  ⟨Network.ofController A,Network.polynomial _,Network.controller_eq A⟩

end
end OwfCommit.CircuitModel
