import OwfCommit.Circuits.Participants.Verifier
import OwfCommit.Circuits.Simulation.Simulator
import OwfCommit.Simulation.RetainedOutput

/-!
# Repeated verifier interactions and joint input states

The circuit verifier and its compiled finite program induce the same real
channel against the honest prover. The comparison holds on every input,
including one entangled with a reference. The simulator is selected once per
controller.
-/
namespace OwfCommit.CircuitModel
open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open HamiltonianProtocol InputSizedVerifier
open SZKApproximateRepeats (RoundFamily)
open CircuitSimulator (Certified Implementation)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native)

def schedule : SequentialVerifier.Schedule :=
  SZKApproximateRepeats.schedule verifiers (fun A => S (Controller.compile A))

def views : RelationViewModel := CompiledViews.model D (schedule S).model

def standard : CompactVerifier.Programs Hs Ms :=
  CompactVerifier.Programs.ofWire F L native

def comparison : RelationViewModel :=
  CompiledViews.model D ((standard F L).approxSchedule F L S).model

theorem realRound_eq (A : Controller) (P : BitProtocol) (n h : ℕ)
    (g : Graph h) (C : Cycle h) (d : ℕ) (i : Fin (SequentialSoundness.logSquaredRounds n)) :
    SampledHonest.realRound verifiers A P n h g C d i =
      (standard F L).realRound F L A.compile P n h g C d i := by
  rw [CompactVerifier.realRound_wire]
  have eq : verifiers.round A P n h g d i =
      ((standard F L).toWire F L).round A.compile P n h g d i := by
    change _ = (CompactVerifier.WireLogic.ofWire (F n) (L n)
      (native.round A.compile P n h g d i)).toWire (F n) (L n)
    rw [CompactVerifier.WireLogic.toWire_ofWire]
    exact verifier_eq A P ⟨n,h,g,d,i⟩
  unfold SampledHonest.realRound
  rw [eq]

theorem real_eq (A : Controller) :
    (views D S).real A = (comparison D F L S).real A.compile := by
  have rounds : (schedule S).real A =
      ((standard F L).approxSchedule F L S).real A.compile := by
    funext P n h g C d i
    exact realRound_eq F L A P n h g C d i
  funext P n x w d
  simp only [views,comparison,CompiledViews.model,SequentialVerifier.Schedule.model,rounds]

theorem simulated_eq (A : Controller) :
    (views D S).simulated A = (comparison D F L S).simulated A.compile := rfl

/--
Compiling both controllers preserves the real and simulated states for
every true sample, including the reference.
-/
theorem joint_views (A B : Controller) (P : BitProtocol) (n : ℕ) (X : TrueSample R) :
    (views D S).views P A B n X = (comparison D F L S).views P A.compile B.compile n X := by
  simp only [RelationViewModel.views,real_eq D F L S A,simulated_eq D F L S B]

theorem secure_with {P : BitProtocol}
    (old : SourceSimulator.SecureWith (R := R) (comparison D F L S) P id) :
    SourceSimulator.SecureWith (R := R) (views D S) P id := by
  intro A c k
  obtain ⟨ε,small,bound⟩ := old (Controller.compile A) c k
  refine ⟨ε,small,?_⟩
  intro n X len
  have e := joint_views D F L S A A P n X
  exact le_trans (le_of_eq (congrArg (fun u => u.traceDistance) e)) (bound n X len)

/--
Carry the simulator certificate to circuit views. It includes the time
bound and the conditional action on arbitrary joint inputs.
-/
theorem physical_simulator {P : BitProtocol}
    (old : SourceSimulator.SecureWith (R := R) (comparison D F L S) P id)
    (cert : Certified D (comparison D F L S) P id) :
    Certified D (views D S) P id := by
  obtain ⟨B,h,_⟩ := cert
  let B' := fun A : Controller => B A.compile
  have impl : Implementation D (views D S) P id B' :=
    ⟨fun A => h.joint (Controller.compile A),fun A => h.time (Controller.compile A)⟩
  exact ⟨B',impl,impl.secure (secure_with D F L S old)⟩

end
end OwfCommit.CircuitModel
