import OwfCommit.Binding.NativeCommitmentTheorem
import OwfCommit.Arguments.RelationExecution
import OwfCommit.Model.ProtocolCost

/-!
# Security of the graph argument after a witness-preserving reduction

Perfect correctness gives completeness on every honest tape. Collapse-binding bounds
acceptance on generated false instances. Statistical hiding bounds the distance between
the real verifier view and its simulation on true instances.
-/

namespace OwfCommit.ArgumentTheorem

open ArgumentReduction GraphSoundness VerifierSimulation RelationExecution SequentialSoundness ProtocolCost
open scoped ENNReal

/-- Operational inputs for the graph argument and its use on the original
    statement. The graph compiler and the verifier simulator are single
    programs across security parameters. -/
structure Execution {K R} (D : WitnessPreservingReduction K R) (B : SenderSemantics)
    (V : ViewModel) (S : FalseRuns R) (W : RelationViewModel) (P : BitProtocol) where
  graph : SoundnessRealization B.execution P
  simulator : SimulatorRealization V P
  falseRuns : FalseCompilation D S graph
  verifierRuns : VerifierCompilation D P W V

/-- Completeness holds for all honest tapes and challenge sequences. For each prover the
acceptance probability averaged over its joint generation and interaction is negligible.
On true inputs one simulator per verifier handles all witnesses and joint auxiliary
states. -/
structure ArgumentSecurity {K R} (D : WitnessPreservingReduction K R)
    (S : FalseRuns R) (W : RelationViewModel) (P : BitProtocol) : Prop where
  complete : ∀ (n : ℕ) (x w : Message), R x w →
    ∀ (tapes : Fin (logSquaredRounds n) → RoundTapes P n (D.target n x).vertices)
      (challenges : Fin (logSquaredRounds n) → Bool),
      repeatedCheck P n (D.target n x).graph (D.repeatedRun P n x w tapes challenges) = true
  sound : ∀ A : S.Program, Negligible (fun n => S.experiment D P A n true)
  zeroKnowledge : W.StatisticalSimulation P R

/-- Worst-case running times for the interpreted honest programs. The
    verifier clock receives only the statement. -/
structure HonestClocks where
  prover : BitProtocol → ℕ → Message → Message → ℕ
  verifier : BitProtocol → ℕ → Message → ℕ

private def publicLength (_ : ℕ) (xw : Message × Message) : ℕ := xw.1.length

private def privateLength (party : Party) (_ : ℕ) (xw : Message × Message) : ℕ :=
  match party with
  | .prover => xw.2.length
  | .verifier => 0

def HonestClocks.time (H : HonestClocks) (P : BitProtocol) (party : Party)
    (n : ℕ) (xw : Message × Message) : ℕ :=
  match party with
  | .prover => H.prover P n xw.1 xw.2
  | .verifier => H.verifier P n xw.1

/-- Bound the honest programs by polynomials in their external input sizes. Only the
prover's size includes the witness length. -/
def HonestClocks.Polynomial (H : HonestClocks) (P : BitProtocol) : Prop :=
  PolynomialBudget (externalInputSize publicLength privateLength) (H.time P)

/-- Bound the tape lengths and account for the operations of both honest parties on the
graph produced by the reduction. -/
structure HonestAccounting {K R} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (H : HonestClocks) where
  tapes : Party → ℕ → Message × Message → ℕ
  tapeBound : PolynomialBudget (externalInputSize publicLength privateLength) tapes
  operations : CostRealization publicLength privateLength tapes
    (fun n xw => (D.target n xw.1).vertices) (H.time P)

theorem HonestAccounting.polynomial {K R D P H} (A : HonestAccounting (K := K) (R := R) D P H) :
    H.Polynomial P := A.operations.polynomial_in_input A.tapeBound

/-- Transfer the three commitment guarantees through the graph execution and its two
compilations to obtain completeness, soundness and statistical simulation for the source
relation. -/
theorem argument_of_commitment {K R D B V S W P}
    (L : Execution (K := K) (R := R) D B V S W P) (correct : PerfectlyCorrect P)
    (hide : StatisticallyHiding B.execution P) (bind : CollapseBinding B.execution P) :
    ArgumentSecurity D S W P where
  complete n _ _ hw tapes challenges := D.repeated_perfectCompleteness P correct n hw tapes challenges
  sound := L.falseRuns.sound bind
  zeroKnowledge := L.verifierRuns.secure (L.simulator.secure hide)

/-- Start with the particular OWF, tree protocol and base-hash family of
    the commitment construction. The same public bit protocol P is used in
    every graph commitment, the opening game, and the simulated interaction. -/
theorem argument_of_native_construction {K R D B V S W P d M f F}
    (hf : IsPostQuantumOWF (d := d) M f) (C : NativeConstruction M B f P F)
    (L : Execution (K := K) (R := R) D B V S W P) :
    B.execution.uniformClassicalP P ∧ ArgumentSecurity D S W P := by
  obtain ⟨eff,correct,hide,bind⟩ := C.security hf
  exact ⟨eff,argument_of_commitment L correct hide bind⟩

/-- Existential formulation for any encoded relation equipped with a
    witness-preserving polynomial reduction. The supplied execution models
    establish what their program carriers and transition laws denote. -/
theorem exists_argument_of_pqowf {K R D B V S W d M f} (H : HonestClocks)
    (hf : IsPostQuantumOWF (d := d) M f)
    (build : ∃ P F, Nonempty (NativeConstruction M B f P F))
    (compile : ∀ P, B.execution.uniformClassicalP P → PerfectlyCorrect P →
      Nonempty (Execution (K := K) (R := R) D B V S W P) ∧ Nonempty (HonestAccounting D P H)) :
    ∃ P : BitProtocol, B.execution.uniformClassicalP P ∧ H.Polynomial P ∧
      ArgumentSecurity D S W P := by
  obtain ⟨P,F,⟨C⟩⟩ := build
  obtain ⟨⟨L⟩,⟨A⟩⟩ := compile P C.efficient C.honestOpening.perfectlyCorrect
  obtain ⟨eff,secure⟩ := argument_of_native_construction hf C L
  exact ⟨P,eff,A.polynomial,secure⟩

end OwfCommit.ArgumentTheorem
