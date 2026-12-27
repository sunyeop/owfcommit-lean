import OwfCommit.Circuits.Frontier.Cost
import OwfCommit.Circuits.Ancillas.SenderLaw
import OwfCommit.Circuits.Ancillas.ParticipantCost
import OwfCommit.Circuits.GateLists.Label

/-!
# Collapse binding for adaptive senders with fresh work qubits

One target device is chosen for the entire security parameter family.
Its ordinary unmeasured opening register is labelled by a reversible
circuit. The independent source experiment measures within the sender
programs and uses the same receiver coins and stopping rule throughout.
-/
namespace OwfCommit.CircuitFreshParticipant

open NativeSenderOpening
open FrontierCircuit (Device)
open CircuitModel (Network)
open CircuitModel.BitPrefix (law)
open WordAlgorithmGrowth (Poly)
open HonestImplementationTiming (Efficient)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open UniformTuringMachine (Polynomial)
open StackProgramUnary (ones)
open CircuitLabel (Implementation)
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 890000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

def interpreter : Interpreter where
  Program := Family
  circuit _ A n := A.circuit n

def execution : ExecutionModel :=
  (interpreter.semantics Efficient (fun _ _ _ => true)).execution

variable (P : BitProtocol) (A : Family) (B : Device)

structure Matches : Prop where
  retained : ∀ n live, law (B.denote.sender n) P n live = law (A.circuit n) P n live
  scores : ∀ n live b, OpeningMixture.score (test (B.denote.sender n) P n live) P n b =
    OpeningMixture.score (test (A.circuit n) P n live) P n b

theorem Matches.gap (h : Matches P A B) (n : ℕ) (live : Transcript → Bool) :
    (test (B.denote.sender n) P n live).signedGap P n =
    (test (A.circuit n) P n live).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [h.scores n live false,h.scores n live true]
  rfl

theorem compile (r : Poly id P.rounds) :
    ∃ B : Device, Matches P A B := by
  obtain ⟨c,k,cap⟩ := r
  obtain ⟨M,H⟩ := A.install c k
  let T := Device.ofNetwork (Network.ofHardware M)
  have e : A.Installed c k T.denote := by rw [show T.denote = _ from Device.hardware M]; exact H
  exact ⟨T,fun n live => (e.same P n (cap n) live).1,
    fun n live => (e.same P n (cap n) live).2⟩

theorem binding (r : Poly id P.rounds) (h : CollapseBinding Device.execution P) :
    CollapseBinding execution P := by
  intro C
  obtain ⟨T,m⟩ := compile P C r
  have e : (fun n => (Device.execution.openingTest P T n).signedGap P n) =
      (fun n => (execution.openingTest P C n).signedGap P n) :=
    funext fun n => m.gap P C T n (fun _ => true)
  have h' := h T
  simp only [show ∀ n, (Device.execution.openingTest P T n).signedGap P n =
    (execution.openingTest P C n).signedGap P n from fun n => congrFun e n] at h'
  exact h'

def Physical : Prop :=
  A.Cost ∧ Poly id (A.budget P) ∧
    ∃ B : Device, Matches P A B ∧ Device.SenderCost P B ∧
    ∃ L : Implementation B, Polynomial id ones L.layout ∧ L.Budget P ∧
      (∀ n live, L.gap P n live = (test (A.circuit n) P n live).signedGap P n) ∧
      Negligible (fun n => ENNReal.ofReal |L.gap P n (fun _ => true)|)

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

theorem physical : Physical (protocol hf) A := by
  have r := StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds
  obtain ⟨T,h⟩ := compile (protocol hf) A r
  obtain ⟨L,p,b,g,t⟩ := CircuitLabel.security hf T
  exact ⟨A.cost,A.budget_poly _ r,T,h,Device.sender_cost hf T,L,p,b,
    fun n live => (g n live).trans (h.gap _ _ _ n live),t⟩

theorem secure : CollapseBinding execution (protocol hf) ∧
    ∀ A, Physical (protocol hf) A := by
  have r := StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds
  exact ⟨binding (protocol hf) r ((Device.binding_machine_iff _ r).mpr
    (FixedExecution.collapse_binding hf)),fun A => physical A hf⟩

end
end OwfCommit.CircuitFreshParticipant
