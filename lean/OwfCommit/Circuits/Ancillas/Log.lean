import OwfCommit.Circuits.Ancillas.Views

/-!
# Public event logs for adaptive verifiers with temporary work qubits

Attach the observer to the adaptive verifier before deferring any
measurements. The compiled device and the adaptive verifier share a
retained-state simulator. Discarding the log recovers the private view even
when the verifier is entangled with a reference.
-/
namespace OwfCommit.FreshAncilla

open FrontierCircuit (Device)
open FrontierCircuit.Simulation (Physical physical)
open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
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
  (S : RoundFamily InputSizedVerifier.native) (P : BitProtocol) (q : Device → Hardware)

def compact : Programs Hs Ms := Programs.ofWire F L programs

theorem wire : (compact F L).toWire F L = programs :=
  Programs.toWire_ofWire F L programs

theorem round_wire (B : Family) (n h : ℕ) (g : HamiltonianProtocol.Graph h) (d : ℕ)
    (i : Fin (SequentialSoundness.logSquaredRounds n)) :
    ((compact F L).toWire F L).round B P n h g d i = programs.round B P n h g d i :=
  CompactVerifier.WireLogic.toWire_ofWire _ _ _

def asCompact : RelationViewModel :=
  model D ((compact F L).approxSchedule F L (fun A => S (select q A))).model

theorem real_compact (B : Family) :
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

theorem joint_compact (B : Family) (n : ℕ) (X : TrueSample R) :
    (asCompact D F L S q).views P B B n X =
      (views D S q).views P B (select q B) n X := by
  simp only [RelationViewModel.views,real_compact D F L S q B]
  rfl

/--
Tracing out the external log recovers the joint private and reference
state of the real verifier.
-/
theorem full_marginal (B : Family) (n : ℕ) (X : TrueSample R) :
    (withReference (discard X.privateDim (logFor programs B P n D X).width)
      X.referenceDim).apply ((fullViews programs B P n D X).state false) =
    ((views D S q).views P B (select q B) n X).state false :=
  TranscriptBridge.full_marginal programs B P n D X

/--
Statistical log security and a physical simulator with the specified
circuit guarantees for transcript processing.
-/
def Logged : Prop :=
  Logs D F L (compact F L) (fun B => S (select q B)) P ∧
    ∃ alg : Device → Algorithm, Physical D (views D S q) P (select q) (alg ∘ Family.target) ∧
      CircuitLogs D F L (compact F L) (fun B => S (select q B)) P (alg ∘ Family.target)

theorem logged {U : SenderSemantics} (hide : StatisticallyHiding U.execution P)
    (h : Device.Security D S P q) : Logged D F L S P q := by
  obtain ⟨alg,raw,_⟩ := h.circuit
  have impl := implementation D S q P raw
  have zk := secure_with D S q P h
  have secure : SourceSimulator.SecureWith (R := R) (asCompact D F L S q) P id := by
    intro A c k
    obtain ⟨ε,small,secure⟩ := zk A c k
    refine ⟨ε,small,?_⟩
    intro n X hx
    rw [id_eq,joint_compact]
    exact secure n X hx
  exact ⟨TranscriptBridge.logs_of_hiding_and_simulation _ _ _ _ _ _ hide secure,alg,
    physical _ _ _ _ _ impl (impl.secure zk),TranscriptBridge.circuit_logs D F L
      (compact F L) _ P _ ⟨impl.joint,impl.time⟩ secure⟩

end
end OwfCommit.FreshAncilla
