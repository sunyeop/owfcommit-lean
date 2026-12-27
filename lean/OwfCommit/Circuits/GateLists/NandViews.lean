import OwfCommit.Circuits.Participants.VerifierCompile
import OwfCommit.Circuits.Participants.RoundCongruence
import OwfCommit.Circuits.GateLists.Alphabet

/-!
# Zero knowledge for the length-generated verifier arrays

The physical input width is chosen by the verifier. No bound on any
untrusted request is used to establish the simulation. The equality on
joint operators accounts for every round and the private and reference
registers. The negligible error remains exactly the previous one.
-/
namespace OwfCommit.CircuitModel.NandVerifier

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open HamiltonianProtocol
open InputSizedVerifier (native)
open SZKApproximateRepeats (RoundFamily)
open CircuitSimulator (Certified Implementation)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2650

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native)

def programs : NativePrograms where
  Verifier := NandVerifier
  round A P n h g d i := A.denote.verifier P ⟨n,h,g,d,i⟩

def schedule : SequentialVerifier.Schedule :=
  SZKApproximateRepeats.schedule programs (fun A => S (toHardware A))

def views : RelationViewModel := CompiledViews.model D (schedule S).model

theorem realRound_eq (A : NandVerifier) (P : BitProtocol) (n h : ℕ)
    (g : HamiltonianProtocol.Graph h) (C : HamiltonianProtocol.Cycle h)
    (d : ℕ) (i : Fin (SequentialSoundness.logSquaredRounds n)) :
    SameChannel (SampledHonest.realRound programs A P n h g C d i)
      ((standard F L).realRound F L A.toHardware P n h g C d i) := by
  have e : SampledHonest.realRound CircuitAlphabet.programs (machine A.toHardware)
      P n h g C d i = (standard F L).realRound F L A.toHardware P n h g C d i := by
    rw [CompactVerifier.realRound_wire]
    have eq : CircuitAlphabet.programs.round (machine A.toHardware) P n h g d i =
        ((standard F L).toWire F L).round A.toHardware P n h g d i := by
      change _ = (CompactVerifier.WireLogic.ofWire (F n) (L n)
        (native.round A.toHardware P n h g d i)).toWire (F n) (L n)
      rw [CompactVerifier.WireLogic.toWire_ofWire]
      exact machine_verifier A.toHardware P ⟨n,h,g,d,i⟩
    unfold SampledHonest.realRound
    rw [eq]
  rw [← e]
  intro r ρ
  exact A.correct.realRound P ⟨n,h,g,d,i⟩ C ρ

theorem real_eq (A : NandVerifier) (P : BitProtocol) (n : ℕ) (x w : Message) (d : ℕ) :
    SameChannel ((views D S).real A P n x w d)
      ((comparison D F L S).real A.toHardware P n x w d) :=
  SameChannel.real D (U := schedule S) (V := (standard F L).approxSchedule F L S)
    (A := A) (B := A.toHardware) P (realRound_eq F L A P) n x w d

theorem joint_views (A B : NandVerifier) (P : BitProtocol) (n : ℕ) (X : TrueSample R) :
    (views D S).views P A B n X =
      (comparison D F L S).views P A.toHardware B.toHardware n X :=
  SameChannel.views (U := views D S) (V := comparison D F L S) A A.toHardware B B.toHardware
    P n X (real_eq D F L S A P n X.statement X.witness X.privateDim) (fun _ => rfl)

theorem secure_with {P : BitProtocol}
    (old : SourceSimulator.SecureWith (R := R) (comparison D F L S) P id) :
    SourceSimulator.SecureWith (R := R) (views D S) P id := by
  intro A c k
  obtain ⟨ε,small,bound⟩ := old (toHardware A) c k
  refine ⟨ε,small,?_⟩
  intro n X len
  have e := joint_views D F L S A A P n X
  exact le_trans (le_of_eq (congrArg (fun u => u.traceDistance) e)) (bound n X len)

theorem physical_simulator {P : BitProtocol}
    (old : SourceSimulator.SecureWith (R := R) (comparison D F L S) P id)
    (cert : Certified D (comparison D F L S) P id) :
    Certified D (views D S) P id := by
  obtain ⟨B,h,_⟩ := cert
  let B' := fun A : NandVerifier => B A.toHardware
  have impl : Implementation D (views D S) P id B' :=
    ⟨fun A => h.joint (toHardware A),fun A => h.time (toHardware A)⟩
  exact ⟨B',impl,impl.secure (secure_with D F L S old)⟩

end
end OwfCommit.CircuitModel.NandVerifier
