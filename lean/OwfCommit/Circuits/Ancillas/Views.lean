import OwfCommit.Circuits.Ancillas.Watch

/-!
# Verifier views with temporary qubits across repeated interactions

The adaptive verifier releases its work qubits after each call and retains
its private register. Its compiled device gives the same real and simulated
views, including correlations with a reference. A single simulator
implementation serves both descriptions.
-/
namespace OwfCommit.FreshAncilla

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open HamiltonianProtocol GuessCircuitCost
open CircuitModel (SameChannel)
open FrontierCircuit (Device)
open FrontierCircuit.Simulation (Physical physical)
open SZKApproximateRepeats (RoundFamily)
open SharedOpeningProgram (Hardware)
open CircuitSimulator (Implementation Algorithm)
open ArgumentTheorem (ArgumentSecurity)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000
set_option maxRecDepth 3100

def select (s : Device → Hardware) : Family → Hardware := s ∘ Family.target

def schedule (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware) :
    SequentialVerifier.Schedule where
  Verifier := Family
  Simulator := Hardware
  compile := select s
  real := SampledHonest.realRound programs
  simulated := S

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (S : RoundFamily InputSizedVerifier.native) (s : Device → Hardware) (P : BitProtocol)

def views : RelationViewModel := CompiledViews.model D (schedule S s).model

theorem round (A : Family) (J : Round) (C : Cycle J.h) :
    SameChannel (SampledHonest.realRound programs A P J.n J.h J.graph C J.d J.i)
      (SampledHonest.realRound Device.programs A.target P J.n J.h J.graph C J.d J.i) :=
  A.target_matches.realRound P J C

theorem repeated (A : Family) (n : ℕ) (x w : Message) (d : ℕ) :
    SameChannel ((views D S s).real A P n x w d)
      ((Device.views D S s).real A.target P n x w d) :=
  SameChannel.real D (U := schedule S s) (V := Device.schedule S s)
    (A := A) (B := A.target) P
    (fun m h g C k i => round P A ⟨m,h,g,k,i⟩ C) n x w d

/--
Compilation preserves both members of the view comparison for a fixed
simulator and any true sample.
-/
theorem joint (A : Family) (M : Hardware) (n : ℕ) (X : TrueSample R) :
    (views D S s).views P A M n X =
      (Device.views D S s).views P A.target M n X :=
  SameChannel.views (U := views D S s) (V := Device.views D S s)
    A A.target M M P n X (repeated D S s P A n X.statement X.witness X.privateDim)
    (fun _ => rfl)

theorem to_hardware (old : Device.Security D S P s) (A : Family)
    (J : Round) (C : Cycle J.h) :
    SameChannel (SampledHonest.realRound programs A P J.n J.h J.graph C J.d J.i)
      (SampledHonest.realRound InputSizedVerifier.native (select s A) P J.n J.h J.graph C J.d J.i) := by
  intro r ρ
  exact (round P A J C ρ).trans (old.exact A.target _ _ _ _ _ _ ρ)

theorem secure_with (old : Device.Security D S P s) :
    SourceSimulator.SecureWith (R := R) (views D S s) P (select s) := by
  intro A c k
  obtain ⟨ε,small,h⟩ := old.readouts A.target c k
  refine ⟨ε,small,fun n X len => ?_⟩
  rw [joint D S s P]
  exact (h n X len).1

theorem implementation {alg : Device → Algorithm}
    (impl : Implementation D (Device.views D S s) P s alg) :
    Implementation D (views D S s) P (select s) (alg ∘ Family.target) :=
  ⟨fun A => impl.joint A.target,fun A => impl.time A.target⟩

/--
Exact real-round agreement, argument security and retained readouts, with
a common physical simulator for the adaptive verifier and its generated
device.
-/
structure Security : Prop where
  exact : ∀ A : Family, ∀ (J : Round) (C : Cycle J.h),
    SameChannel (SampledHonest.realRound programs A P J.n J.h J.graph C J.d J.i)
      (SampledHonest.realRound InputSizedVerifier.native (select s A) P J.n J.h J.graph C J.d J.i)
  games : ArgumentSecurity D (Device.runs R) (views D S s) P
  readouts : RetainedView.Readouts (R := R) (views D S s) P (select s)
  circuit : ∃ alg : Device → Algorithm,
    Physical D (Device.views D S s) P s alg ∧
      Physical D (views D S s) P (select s) (alg ∘ Family.target)

/--
Use equality of the real channels and the shared simulator to transfer
device security to verifiers with temporary work qubits.
-/
theorem transfer (old : Device.Security D S P s) : Security D S s P := by
  have zk := secure_with D S s P old
  obtain ⟨alg,h,bound⟩ := old.circuit
  have h' := implementation D S s P h
  exact ⟨to_hardware D S s P old,
    ⟨old.games.complete,old.games.sound,fun A => ⟨select s A,zk A⟩⟩,
    RetainedView.readouts_of_secure_simulator zk,alg,physical _ _ _ _ _ h bound,
    physical _ _ _ _ _ h' (h'.secure zk)⟩

end
end OwfCommit.FreshAncilla
