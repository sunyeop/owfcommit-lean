import OwfCommit.Circuits.Ancillas.CostSession
import OwfCommit.Circuits.Ancillas.Views
import OwfCommit.Circuits.Frontier.Cost

/-!
# Cost of verification with temporary quantum storage

The source estimates use the work and history bits and the TM0 controllers
of the adaptive verifier. Target estimates use the installed gate arrays,
their selectors and the target outcomes. The query correspondence is
valid at every reference dimension and does not identify the two
sets of Kraus indices.
-/
namespace OwfCommit.FreshAncilla.Family

open ArgumentReduction ClassicalInteraction HamiltonianProtocol MatrixGuess SequentialSoundness
open CircuitContinuation (Matches)
open FrontierCircuit (Device)
open CircuitVerifierCost (calls size_eq)
open UniformDirectedCompiler (Compiler)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2900

variable {R : Relation} (A : Family)
  {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (C : Compiler R)

theorem compiler_time (P : BitProtocol) (n : ℕ) (x : Message) (m : ℕ) :
    let y := C.toBinary.statement n x
    let h := ((DirectedHamiltonian.decodeGraph y).1 + 1) * 3
    let s := n + h + Nat.clog 2 (m * 2^(2*x.length+1)) + 1
    A.effort C.toBinary.toReduction P n x m =
      C.toBinary.statementTime n x + DirectedHamiltonian.graphClock y +
      SourceSimulator.registerCost x +
      logSquaredRounds n * (entries h * P.rounds n + 2) * A.unitCost s := by
  dsimp only
  rw [effort,size_eq]
  rfl

def Cost (P : BitProtocol) : Prop :=
  ∃ c k : ℕ, ∀ (n : ℕ) (x : Message) (m : ℕ) (ws : List Message) j,
    ∃ a t, A.Path ((A.repeated C.toBinary.toReduction P n x m ws).kraus () j) a t ∧
      a ≤ ws.length * calls P n (C.toBinary.toReduction.target n x).vertices ∧
      ws.length * (C.toBinary.statementTime n x +
        DirectedHamiltonian.graphClock (C.toBinary.statement n x)) + t ≤
          ws.length * (c * (n + x.length + Nat.clog 2 m + 1)^k)

theorem cost : A.Cost C (protocol hf) := by
  obtain ⟨E⟩ := (ProtocolConstructionEndpoint.honest_efficiency_correctness_hiding hf).1
  exact A.worst_case C.toBinary.toReduction _ E.scale.rounds

theorem source_and_target :
    Matches A.verifier A.target.denote ∧ Poly id A.verifier.cap ∧
      A.Cost C (protocol hf) ∧ Device.VerifierCost C (protocol hf) A.target :=
  ⟨A.target_matches,A.cap_poly,A.cost hf C,Device.verifier_cost hf A.target C⟩

theorem compiled_paths
    (S : SZKApproximateRepeats.RoundFamily InputSizedVerifier.native)
    (s : Device → SharedOpeningProgram.Hardware) (P : BitProtocol)
    (n : ℕ) (x w : Message) (m : ℕ) :
    A.Metered C.toBinary.toReduction P n x m
      ((views C.toBinary.toReduction S s).real A P n x w m) :=
  A.metered_schedule C.toBinary.toReduction P (schedule S s) A rfl n x w m

end
end OwfCommit.FreshAncilla.Family
