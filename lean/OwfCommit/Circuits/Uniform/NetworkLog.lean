import OwfCommit.Circuits.Participants.FullVerifier
import OwfCommit.Transcripts.Simulation.Basic

/-!
# External observations of the circuit verifier itself

Channel equality alone need not imply equality after recording events.
Here the compact presentation is taken directly from the network. Its
round logic, hence also every observed wire event, is recovered verbatim.
The simulator is the same physical algorithm selected for retained views.
-/
namespace OwfCommit.CircuitModel.Network

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open InputSizedVerifier (native)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open CircuitSimulator (Certified Implementation Algorithm)
open CompactVerifier (Programs)
open TranscriptBridge (Logs CircuitLogs fullViews logFor)
open OutputChannel (discard)
open CompiledViews (model withReference)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2800

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native) (P : BitProtocol) (select : Network → Hardware)

def compact : Programs Hs Ms := Programs.ofWire F L programs

theorem wire : (compact F L).toWire F L = programs :=
  Programs.toWire_ofWire F L programs

theorem round_wire (B : Network) (n h : ℕ) (g : HamiltonianProtocol.Graph h) (d : ℕ)
    (i : Fin (SequentialSoundness.logSquaredRounds n)) :
    ((compact F L).toWire F L).round B P n h g d i = programs.round B P n h g d i :=
  CompactVerifier.WireLogic.toWire_ofWire _ _ _

def asCompact : RelationViewModel :=
  model D ((compact F L).approxSchedule F L (fun A => S (select A))).model

theorem real_compact (B : Network) :
    (asCompact D F L S select).real B = (views D S select).real B := by
  have rounds : (compact F L).realRound F L B = (schedule S select).real B := by
    funext P n h g C d i
    rw [CompactVerifier.realRound_wire]
    change _ = SampledHonest.realRound programs B P n h g C d i
    unfold SampledHonest.realRound
    rw [round_wire]
  funext P n x w d
  simp only [asCompact,views,CompiledViews.model,SequentialVerifier.Schedule.model,
    CompactVerifier.Programs.approxSchedule,rounds]

theorem joint_compact (B : Network) (n : ℕ) (X : TrueSample R) :
    (asCompact D F L S select).views P B B n X =
      (views D S select).views P B (select B) n X := by
  simp only [RelationViewModel.views,real_compact D F L S select B]
  rfl

/-- The marginal of the full external log is the actual joint state
of the verifier circuit and its reference. -/
theorem full_marginal (B : Network) (n : ℕ) (X : TrueSample R) :
    (withReference (discard X.privateDim (logFor programs B P n D X).width)
      X.referenceDim).apply ((fullViews programs B P n D X).state false) =
    ((views D S select).views P B (select B) n X).state false :=
  TranscriptBridge.full_marginal programs B P n D X

def Logged : Prop :=
  Logs D F L (compact F L) (fun B => S (select B)) P ∧
    ∃ alg : Network → Algorithm, Implementation D (views D S select) P select alg ∧
      CircuitSimulator.SecureWith D (views D S select) P alg ∧
      CircuitLogs D F L (compact F L) (fun B => S (select B)) P alg

theorem logged {B : SenderSemantics} (hide : StatisticallyHiding B.execution P)
    (cert : Certified D (views D S select) P select) : Logged D F L S P select := by
  obtain ⟨alg,impl,bound⟩ := cert
  have secure : SourceSimulator.SecureWith (R := R) (asCompact D F L S select) P id := by
    intro A c k
    obtain ⟨ε,small,h⟩ := bound A c k
    refine ⟨ε,small,?_⟩
    intro n X hx
    rw [id_eq,joint_compact,← impl.distance]
    exact (h n X hx).1
  exact ⟨TranscriptBridge.logs_of_hiding_and_simulation _ _ _ _ _ _ hide secure,alg,impl,bound,
    TranscriptBridge.circuit_logs D F L (compact F L) _ P alg
      ⟨impl.joint,impl.time⟩ secure⟩

end
end OwfCommit.CircuitModel.Network
