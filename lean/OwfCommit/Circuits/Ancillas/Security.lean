import OwfCommit.Circuits.Ancillas.Graph
import OwfCommit.Circuits.Ancillas.GraphCost
import OwfCommit.Circuits.Ancillas.Buffer
import OwfCommit.Circuits.Ancillas.CostEndpoint
import OwfCommit.Circuits.Ancillas.Events
import OwfCommit.Circuits.Interactions.ReadoutFields

/-!
# The NP experiment with independently generated temporary registers

The prover source jointly samples a false statement and quantum memory.
Its subsequent strategy can allocate a new workspace on each call.
The verifier may do the same. Both use the given compiler, reduction
and protocol for the entire experiment.
-/
namespace OwfCommit.FreshAncilla

open ArgumentReduction
open ArgumentTheorem (ArgumentSecurity)
open FrontierCircuit (Device)
open UniformDirectedCompiler (Compiler)
open TranscriptBuffer (Processor Buffers Scheduled)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open CircuitReadout (FreshFields)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 960000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

variable {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R)
  (P : BitProtocol)

theorem graph_security (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware)
    (secured : Security D S s P) : ArgumentSecurity D (CircuitFreshGraph.runs R) (views D S s) P := by
  refine ⟨secured.games.complete,?_,secured.games.zeroKnowledge⟩
  intro A
  change CircuitFreshGraph.Prover R at A
  rw [CircuitFreshGraph.Prover.experiment D P A]
  exact secured.games.sound A.target

theorem source_security (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware)
    (secured : Security D S s P) : ArgumentSecurity D (CircuitFreshSource.runs R) (views D S s) P := by
  refine ⟨secured.games.complete,?_,secured.games.zeroKnowledge⟩
  intro A
  change CircuitFreshSource.Prover R at A
  rw [CircuitFreshSource.Prover.experiment D P A]
  exact secured.games.sound A.target

variable (C : Compiler R) (U : Processor)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware)

local notation "D₀" => C.toBinary.toReduction

/--
For a single reduction, permit temporary qubits in source preparation,
subsequent prover moves and verifier calls. The installed provers preserve
the false-statement condition and the entire acceptance experiment. The
verifier guarantees include observed paths and retained readouts.
-/
structure Argument : Prop where
  security : Security D₀ S s P
  measured : ArgumentSecurity D₀ (CircuitFreshSource.runs R) (views D₀ S s) P
  interactive : ArgumentSecurity D₀ (CircuitFreshGraph.runs R) (views D₀ S s) P
  interactions : ∀ A : CircuitFreshGraph.Prover R,
    (A.source.FalseOnly R ↔ A.target.device.denote.FalseOnly R) ∧
    A.Efficient D₀ P ∧ Device.ProverCost D₀ P A.target ∧
    (CircuitFreshGraph.runs R).experiment D₀ P A =
      (Device.runs R).experiment D₀ P A.target
  provers : ∀ A : CircuitFreshSource.Prover R,
    (A.source.FalseOnly R ↔ A.target.device.denote.FalseOnly R) ∧
    A.source.Cost ∧ Device.ProverCost D₀ P A.target ∧
    (CircuitFreshSource.runs R).experiment D₀ P A =
      (Device.runs R).experiment D₀ P A.target
  verifiers : ∀ A : Family, A.Cost C P ∧ Device.VerifierCost C P A.target
  logs : Logged D₀ F L S P s
  fields : FreshFields D₀ F L P S s
  memory : Buffers D₀ P U F L (compact F L) (fun A => S (select s A))
  paths : ∀ A : Family, Scheduled D₀ programs A P U

theorem argument {d : ℕ → ℕ} {f : FunctionFamily d} (h : Secure f)
    (old : Device.Security D₀ S (protocol h) s) :
    Argument (protocol h) C U F L S s := by
  have g := transfer D₀ S s (protocol h) old
  have r := StringCommitment.length_poly (StringCommitment.public_protocol h).rounds
  have logs := logged D₀ F L S (protocol h) s
    (U := FixedExecution.sender) (FixedExecution.commitment h).2.2.1 old
  exact ⟨g,source_security D₀ _ S s g,graph_security D₀ _ S s g,
    fun A => ⟨A.supported,A.efficient D₀ _ r,Device.prover_cost h D₀ A.target,A.experiment D₀ _⟩,
    fun A => ⟨A.supported,A.physical D₀ h⟩,
    fun A => (A.source_and_target h C).2.2,logs,
    CircuitReadout.fresh D₀ F L _ S s logs,
    buffers D₀ F L S s h U,scheduled D₀ h U⟩

end
end OwfCommit.FreshAncilla
