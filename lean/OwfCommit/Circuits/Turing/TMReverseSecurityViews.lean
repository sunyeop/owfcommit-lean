import OwfCommit.Circuits.Turing.TMReverseSecurityGames
import OwfCommit.Circuits.Uniform.NetworkLog

/-!
# One verifier compiler for all retained views

The actual verifier executes its own generated arrays. The compiler
depends only on those arrays and their unary generator. It is fixed
before the security parameter, private state, reference or readout.
-/
namespace OwfCommit.CircuitTMReverse.ArrayNetwork

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open CircuitModel (Network comparison)
open InputSizedVerifier (native)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open CircuitSimulator (Certified Implementation Algorithm)
open ArgumentTheorem (ArgumentSecurity)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700

/-- Reuse one choice for the entire interaction, also on the logged arm. -/
def select (s : Network → Hardware) : ArrayNetwork → Hardware := s ∘ toNetwork

def schedule (S : RoundFamily native) (q : ArrayNetwork → Hardware) :
    SequentialVerifier.Schedule where
  Verifier := ArrayNetwork
  Simulator := Hardware
  compile := q
  real := SampledHonest.realRound programs
  simulated := S

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native) (P : BitProtocol)

def views (q : ArrayNetwork → Hardware) : RelationViewModel :=
  CompiledViews.model D (schedule S q).model

theorem equivalent_iff (A : ArrayNetwork) (M : Hardware) :
    Equivalent P A M ↔ Network.Equivalent P A.toNetwork M := by
  change Equivalent P A M ↔ Equivalent P (ofNetwork A.toNetwork) M
  rw [of_toNetwork]

/-- Equality holds for an arbitrary simulator on the second arm. -/
theorem joint_network (q : ArrayNetwork → Hardware) (s : Network → Hardware)
    (A : ArrayNetwork) (M : Hardware) (n : ℕ) (X : TrueSample R) :
    (views D S q).views P A M n X = (Network.views D S s).views P A.toNetwork M n X := by
  change _ = (views D S q).views P (ofNetwork A.toNetwork) M n X
  rw [of_toNetwork]

variable {P} {s : Network → Hardware} {q : ArrayNetwork → Hardware}

theorem joint_views (A : ArrayNetwork) (a : Equivalent P A (q A))
    (M : Hardware) (n : ℕ) (X : TrueSample R) :
    (views D S q).views P A M n X =
      (comparison D F L S).views P (q A) M n X := by
  rw [joint_network D S P q (fun _ => q A)]
  exact Network.joint_views D F L S (select := fun _ => q A) A.toNetwork
    ((equivalent_iff P A _).mp a) M n X

theorem secure_with (old : Network.Security D S P s) :
    SourceSimulator.SecureWith (R := R) (views D S (select s)) P (select s) := by
  intro A c k
  obtain ⟨ε,small,h⟩ := old.readouts (toNetwork A) c k
  refine ⟨ε,small,fun n X len => ?_⟩
  rw [joint_network D S P (select s) s]
  exact (h n X len).1

theorem implementation {alg : Network → Algorithm}
    (impl : Implementation D (Network.views D S s) P s alg) :
    Implementation D (views D S (select s)) P (select s) (alg ∘ toNetwork) :=
  ⟨fun A => impl.joint (toNetwork A),fun A => impl.time (toNetwork A)⟩

structure Security (P : BitProtocol) (q : ArrayNetwork → Hardware) : Prop where
  exact : ∀ A, Equivalent P A (q A)
  games : ArgumentSecurity D (runs R) (views D S q) P
  readouts : RetainedView.Readouts (R := R) (views D S q) P q
  circuit : Certified D (views D S q) P q

theorem transfer (old : Network.Security D S P s) : Security D S P (select s) := by
  have zk := secure_with D S old
  obtain ⟨alg,h,_⟩ := old.circuit
  have physical := implementation D S h
  exact ⟨fun A => (equivalent_iff P A _).mpr (old.exact A.toNetwork),
    ⟨old.games.complete,(sound_iff D P).mpr old.games.sound,
      fun A => ⟨select s A,zk A⟩⟩,
    RetainedView.readouts_of_secure_simulator zk,⟨alg ∘ toNetwork,physical,physical.secure zk⟩⟩

end
end OwfCommit.CircuitTMReverse.ArrayNetwork
