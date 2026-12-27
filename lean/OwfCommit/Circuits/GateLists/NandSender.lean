import OwfCommit.Circuits.Participants.BitCompiler
import OwfCommit.Circuits.Participants.Games
import OwfCommit.Strings.Security

/-!
# Exact bit-game equivalence, including intermediate transcripts

The same program realizes every public stopping rule. The reverse
simulation preserves the whole opening test because the original clocks
can be used directly as the two input widths.
-/
namespace OwfCommit.CircuitModel.Network

open NativeSenderOpening
open SharedOpeningProgram (Hardware)
open WordAlgorithmGrowth (Poly)
open HonestImplementationTiming (Efficient)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400

def interpreter : Interpreter where
  Program := Network
  circuit _ B n := B.denote.sender n

def execution : ExecutionModel :=
  (interpreter.semantics Efficient (fun _ _ _ => true)).execution

variable (P : BitProtocol)

theorem lower (rounds : Poly id P.rounds) (A : Network) :
    ∃ M : Hardware, ∀ n (live : Transcript → Bool),
      let circuit := A.denote.sender n
      let old := SenderMachine.interpreter.circuit P M n
      BitPrefix.law circuit P n live = BitPrefix.law old P n live ∧
      (∀ b, OpeningMixture.score (test circuit P n live) P n b =
        OpeningMixture.score (test old P n live) P n b) ∧
      (test circuit P n live).signedGap P n = (test old P n live).signedGap P n := by
  obtain ⟨M,h⟩ := A.compile_bit P rounds
  refine ⟨M,fun n live => ?_⟩
  rw [← machine_sender M P n]
  exact ⟨h.retained n live,h.score n live,h.signedGap_live n live⟩

theorem raise (M : Hardware) (n : ℕ) (live : Transcript → Bool) :
    test ((ofHardware M).denote.sender n) P n live =
      test (SenderMachine.interpreter.circuit P M n) P n live := by
  rw [hardware_eq,machine_sender M P]

def gap (E : ExecutionModel) (P : BitProtocol) (A : E.Attack) (n : ℕ) :=
  (E.openingTest P A n).signedGap P n

theorem gaps (rounds : Poly id P.rounds) (f : ℕ → ℝ) :
    (∃ B : Network, gap execution P B = f) ↔
      ∃ M : Hardware, gap FixedExecution.execution P M = f := by
  constructor
  · rintro ⟨B,rfl⟩
    obtain ⟨M,h⟩ := lower P rounds B
    exact ⟨M,funext (fun n => (h n (fun _ => true)).2.2.symm)⟩
  · rintro ⟨M,rfl⟩
    exact ⟨ofHardware M,funext fun n => congrArg (fun t => t.signedGap P n)
      (raise P M n (fun _ => true))⟩

theorem binding_iff (rounds : Poly id P.rounds) :
    CollapseBinding execution P ↔ CollapseBinding FixedExecution.execution P := by
  constructor
  · intro h M
    obtain ⟨B,e⟩ := (gaps P rounds _).mpr ⟨M,rfl⟩
    exact (congrArg (fun g : ℕ → ℝ => Negligible (fun n => ENNReal.ofReal |g n|)) e).mp (h B)
  · intro h B
    obtain ⟨M,e⟩ := (gaps P rounds _).mp ⟨B,rfl⟩
    exact (congrArg (fun g : ℕ → ℝ => Negligible (fun n => ENNReal.ofReal |g n|)) e).mp (h M)

theorem commitment {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) := by
  obtain ⟨fast,ok,hide,bind⟩ := FixedExecution.commitment hf
  have rounds := StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds
  exact ⟨fast,ok,hide,(binding_iff _ rounds).mpr bind⟩

end
end OwfCommit.CircuitModel.Network
