import OwfCommit.Circuits.Participants.RoundCongruence
import OwfCommit.Circuits.Uniform.Network
import OwfCommit.Circuits.GateLists.NandProver

/-!
# Real verifier channels with length-only wiring

One code is used for the whole interaction. A schedule has one fixed
choice of a simulator for each network. Its real part ignores that choice
and runs the verifier's own circuits, without an external size filter.
-/
namespace OwfCommit.CircuitModel.Network

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open HamiltonianProtocol
open InputSizedVerifier (native)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open CircuitSimulator (Certified Implementation)
open ArgumentTheorem (ArgumentSecurity)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2650

def programs : NativePrograms where
  Verifier := Network
  round A P n h g d i := A.denote.verifier P ⟨n,h,g,d,i⟩

def schedule (S : RoundFamily native) (select : Network → Hardware) :
    SequentialVerifier.Schedule where
  Verifier := Network
  Simulator := Hardware
  compile := select
  real := SampledHonest.realRound programs
  simulated := S

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native) (P : BitProtocol)

def views (select : Network → Hardware) : RelationViewModel :=
  CompiledViews.model D (schedule S select).model

def Equivalent (A : Network) (M : Hardware) : Prop :=
  ∀ n h (g : Graph h) (C : Cycle h) d i,
    SameChannel (SampledHonest.realRound programs A P n h g C d i)
      (SampledHonest.realRound native M P n h g C d i)

theorem realize (M : Hardware) : Equivalent P (ofHardware M) M := by
  intro n h g C d i
  have step : programs.round (ofHardware M) P n h g d i = native.round M P n h g d i := by
    change (ofHardware M).denote.verifier P _ = _
    rw [hardware_eq,machine_verifier]
  unfold SampledHonest.realRound
  rw [step]
  intro r ρ
  rfl

theorem compact_round (M : Hardware) (n h : ℕ) (g : Graph h)
    (C : Cycle h) (d : ℕ) (i : Fin (SequentialSoundness.logSquaredRounds n)) :
    SampledHonest.realRound native M P n h g C d i =
      (standard F L).realRound F L M P n h g C d i := by
  rw [CompactVerifier.realRound_wire]
  have eq : native.round M P n h g d i =
      ((standard F L).toWire F L).round M P n h g d i := by
    change _ = (CompactVerifier.WireLogic.ofWire (F n) (L n)
      (native.round M P n h g d i)).toWire (F n) (L n)
    rw [CompactVerifier.WireLogic.toWire_ofWire]
  unfold SampledHonest.realRound
  rw [eq]

variable {P} {select : Network → Hardware}

theorem real (A : Network) (a : Equivalent P A (select A))
    (n : ℕ) (x w : Message) (d : ℕ) :
    SameChannel ((views D S select).real A P n x w d)
      ((comparison D F L S).real (select A) P n x w d) := by
  refine SameChannel.real D (U := schedule S select)
    (V := (standard F L).approxSchedule F L S) (A := A) (B := select A) P ?_ n x w d
  intro n h g C d i r ρ
  have e := a n h g C d i ρ
  rw [compact_round F L P] at e
  exact e

theorem joint_views (A : Network) (a : Equivalent P A (select A))
    (M : Hardware) (n : ℕ) (X : TrueSample R) :
    (views D S select).views P A M n X =
      (comparison D F L S).views P (select A) M n X :=
  SameChannel.views (U := views D S select) (V := comparison D F L S)
    A (select A) M M P n X
    (real D F L S A a n X.statement X.witness X.privateDim) (fun _ => rfl)

theorem secure_with (same : ∀ A, Equivalent P A (select A))
    (old : SourceSimulator.SecureWith (R := R) (comparison D F L S) P id) :
    SourceSimulator.SecureWith (R := R) (views D S select) P select := by
  intro A c k
  obtain ⟨ε,small,bound⟩ := old (select A) c k
  refine ⟨ε,small,?_⟩
  intro n X len
  have e := joint_views D F L S A (same A) (select A) n X
  exact le_trans (le_of_eq (congrArg (fun u => u.traceDistance) e)) (bound n X len)

theorem physical_simulator (h : SourceSimulator.SecureWith (R := R) (views D S select) P select)
    (cert : Certified D (comparison D F L S) P id) :
    Certified D (views D S select) P select := by
  obtain ⟨B,H,_⟩ := cert
  have impl : Implementation D (views D S select) P select (B ∘ select) :=
    ⟨fun A => H.joint (select A),fun A => H.time (select A)⟩
  exact ⟨B ∘ select,impl,impl.secure h⟩

/-- Both prover and verifier use arbitrary networks. The physical
simulator has a separate cost certificate, for this same choice. -/
structure Security (P : BitProtocol) (select : Network → Hardware) : Prop where
  exact : ∀ A, Equivalent P A (select A)
  games : ArgumentSecurity D (NandProver.runs R) (views D S select) P
  readouts : RetainedView.Readouts (R := R) (views D S select) P select
  circuit : Certified D (views D S select) P select

theorem transfer (same : ∀ A, Equivalent P A (select A))
    (old : ArgumentSecurity D
      (CompactGraph.falseRuns F (installed R).machines WireSoundness.verifier)
      (comparison D F L S) P)
    (h : SourceSimulator.SecureWith (R := R) (comparison D F L S) P id)
    (cert : Certified D (comparison D F L S) P id) : Security D S P select := by
  have zk := secure_with D F L S same h
  exact ⟨same,⟨old.complete,(NandProver.sound_iff D P F).mpr old.sound,
    fun A => ⟨select A,zk A⟩⟩,RetainedView.readouts_of_secure_simulator zk,physical_simulator D F L S zk cert⟩

end
end OwfCommit.CircuitModel.Network
