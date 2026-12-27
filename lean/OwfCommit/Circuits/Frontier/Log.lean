import OwfCommit.Circuits.Frontier.Views
import OwfCommit.Circuits.Frontier.Simulation
import OwfCommit.Transcripts.Encoding.Basic

/-!
# External records and the physical simulator of the same device

Translation of the retained channel is insufficient to add an event log.
Here the event observer is applied directly to the Frontier verifier's
own round logic. Its uniform capacity follows from the same polynomial
alphabet bound. The algorithm for predictable fields uses exactly the
Frontier circuit execution certified on the retained arm.
-/
namespace OwfCommit.FrontierCircuit.Device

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
  (S : RoundFamily native) (P : BitProtocol) (q : Device → Hardware)

def compact : Programs Hs Ms := Programs.ofWire F L programs

theorem wire : (compact F L).toWire F L = programs :=
  Programs.toWire_ofWire F L programs

theorem round_wire (B : Device) (n h : ℕ) (g : HamiltonianProtocol.Graph h) (d : ℕ)
    (i : Fin (SequentialSoundness.logSquaredRounds n)) :
    ((compact F L).toWire F L).round B P n h g d i = programs.round B P n h g d i :=
  CompactVerifier.WireLogic.toWire_ofWire _ _ _

def asCompact : RelationViewModel :=
  model D ((compact F L).approxSchedule F L (fun A => S (q A))).model

theorem real_compact (B : Device) :
    (asCompact D F L S q).real B = (views D S q).real B := by
  have rounds : (compact F L).realRound F L B = (schedule S q).real B := by
    funext P n h g C d i
    rw [CompactVerifier.realRound_wire]
    change _ = SampledHonest.realRound programs B P n h g C d i
    unfold SampledHonest.realRound
    rw [round_wire]
  funext P n x w d
  simp only [asCompact,views,CompiledViews.model,SequentialVerifier.Schedule.model,
    CompactVerifier.Programs.approxSchedule,rounds]

theorem joint_compact (B : Device) (n : ℕ) (X : TrueSample R) :
    (asCompact D F L S q).views P B B n X =
      (views D S q).views P B (q B) n X := by
  simp only [RelationViewModel.views,real_compact D F L S q B]
  rfl

/-- The marginal of the full external log is the actual joint state
of the verifier circuit and its reference. -/
theorem full_marginal (B : Device) (n : ℕ) (X : TrueSample R) :
    (withReference (discard X.privateDim (logFor programs B P n D X).width)
      X.referenceDim).apply ((fullViews programs B P n D X).state false) =
    ((views D S q).views P B (q B) n X).state false :=
  TranscriptBridge.full_marginal programs B P n D X

def Logged : Prop :=
  Logs D F L (compact F L) (fun B => S (q B)) P ∧
    ∃ alg : Device → Algorithm, Simulation.Physical D (views D S q) P q alg ∧
      CircuitLogs D F L (compact F L) (fun B => S (q B)) P alg

theorem logged {U : SenderSemantics} (hide : StatisticallyHiding U.execution P)
    (h : Security D S P q) : Logged D F L S P q := by
  obtain ⟨alg,impl,bound⟩ := h.circuit
  have secure : SourceSimulator.SecureWith (R := R) (asCompact D F L S q) P id := by
    intro A c k
    obtain ⟨ε,small,secure⟩ := bound A c k
    refine ⟨ε,small,?_⟩
    intro n X hx
    rw [id_eq,joint_compact,← impl.distance]
    exact (secure n X hx).1
  exact ⟨TranscriptBridge.logs_of_hiding_and_simulation _ _ _ _ _ _ hide secure,alg,
    Simulation.physical _ _ _ _ _ impl bound,TranscriptBridge.circuit_logs D F L
      (compact F L) _ P alg ⟨impl.joint,impl.time⟩ secure⟩

open TranscriptBuffer (Processor Presentation Buffers Capacity Scheduled)

def presentation (A : Device) : Presentation programs A where
  atRound J := A.denote.retime J.size
  polynomial := by
    simp only [← A.network_eq]
    exact CircuitModel.NandVerifier.Reach.alphabet_poly A.network
  wire _ _ := rfl

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : LengthNormalization.Secure f)

local notation "P₀" => ProtocolConstructionEndpoint.protocol h

theorem capacity : Capacity D programs P₀ :=
  TranscriptBuffer.public_capacity_of_presentations h D presentation

theorem scheduled (H : Processor) (A : Device) : Scheduled D programs A P₀ H :=
  TranscriptBuffer.schedule D programs A P₀ H (capacity D h)

theorem buffers (H : Processor) :
    Buffers D P₀ H F L (compact F L) (fun A => S (q A)) := by
  apply TranscriptBuffer.buffers D P₀ H F L (compact F L) _
    (U := FixedExecution.sender) (FixedExecution.commitment h).2.2.1
  rw [wire]
  exact capacity D h

end
end OwfCommit.FrontierCircuit.Device
