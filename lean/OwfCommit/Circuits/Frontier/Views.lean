import OwfCommit.Circuits.Frontier.Device

/-!
# Real interaction with a generated Frontier verifier

The verifier uses its own quantum packet interpreter on the real branch.
One compiler is chosen for the entire protocol, independently of the
private input, reference register, witness, sample and final readout.
-/
namespace OwfCommit.FrontierCircuit.Device

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open HamiltonianProtocol
open CircuitModel (Network SameChannel comparison)
open InputSizedVerifier (native)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open CircuitSimulator (Certified Implementation Algorithm)
open ArgumentTheorem (ArgumentSecurity)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700

def programs : NativePrograms where
  Verifier := Device
  round A P n h g d i := A.denote.verifier P ⟨n,h,g,d,i⟩

def schedule (S : RoundFamily native) (q : Device → Hardware) :
    SequentialVerifier.Schedule where
  Verifier := Device
  Simulator := Hardware
  compile := q
  real := SampledHonest.realRound programs
  simulated := S

def select (s : Network → Hardware) : Device → Hardware := s ∘ network

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native) (P : BitProtocol)

def views (q : Device → Hardware) : RelationViewModel :=
  CompiledViews.model D (schedule S q).model

def Equivalent (A : Device) (M : Hardware) : Prop :=
  ∀ n h (g : Graph h) (C : Cycle h) d i,
    SameChannel (SampledHonest.realRound programs A P n h g C d i)
      (SampledHonest.realRound native M P n h g C d i)

theorem actual {A : Device} {N : Network} (e : A.denote = N.denote)
    (n h : ℕ) (g : Graph h) (C : Cycle h) (d : ℕ)
    (i : Fin (SequentialSoundness.logSquaredRounds n)) :
    SampledHonest.realRound programs A P n h g C d i =
      SampledHonest.realRound Network.programs N P n h g C d i := by
  have round : programs.round A P n h g d i = Network.programs.round N P n h g d i := by
    change A.denote.verifier P _ = N.denote.verifier P _
    rw [e]
  unfold SampledHonest.realRound
  rw [round]

theorem equivalent_iff {A : Device} {N : Network} (e : A.denote = N.denote)
    (M : Hardware) : Equivalent P A M ↔ Network.Equivalent P N M := by
  simp only [Equivalent,Network.Equivalent,actual P e]

theorem from_hardware (M : Hardware) :
    Equivalent P (ofNetwork (Network.ofHardware M)) M :=
  (equivalent_iff P (realize _) M).mpr (Network.realize P M)

theorem compile {d : ℕ → ℕ} {f : FunctionFamily d} (hf : LengthNormalization.Secure f) :
    ∃ q : Device → Hardware, ∀ A, Equivalent (ProtocolConstructionEndpoint.protocol hf) A (q A) := by
  obtain ⟨s,e⟩ := Network.compile hf
  exact ⟨select s,fun A => (equivalent_iff _ A.network_eq.symm _).mpr (e A.network)⟩

theorem joint_network (q : Device → Hardware) (s : Network → Hardware) (A : Device)
    (M : Hardware) (n : ℕ) (X : TrueSample R) :
    (views D S q).views P A M n X = (Network.views D S s).views P A.network M n X := by
  refine SameChannel.views (U := views D S q) (V := Network.views D S s)
    A A.network M M P n X ?_ (fun _ => rfl)
  refine SameChannel.real D (U := schedule S q) (V := Network.schedule S s)
    (A := A) (B := A.network) P ?_ n X.statement X.witness X.privateDim
  intro m h g C d i
  change SameChannel (SampledHonest.realRound programs A P m h g C d i)
    (SampledHonest.realRound Network.programs A.network P m h g C d i)
  rw [actual P A.network_eq.symm]
  exact fun _ => rfl

variable {P} {s : Network → Hardware} {q : Device → Hardware}

theorem joint_views (A : Device) (a : Equivalent P A (q A))
    (M : Hardware) (n : ℕ) (X : TrueSample R) :
    (views D S q).views P A M n X =
      (comparison D F L S).views P (q A) M n X := by
  rw [joint_network D S P q (fun _ => q A)]
  exact Network.joint_views D F L S (select := fun _ => q A) A.network
    ((equivalent_iff P A.network_eq.symm _).mp a) M n X

theorem secure_with (old : Network.Security D S P s) :
    SourceSimulator.SecureWith (R := R) (views D S (select s)) P (select s) := by
  intro A c k
  obtain ⟨ε,small,h⟩ := old.readouts A.network c k
  refine ⟨ε,small,fun n X len => ?_⟩
  rw [joint_network D S P (select s) s]
  exact (h n X len).1

theorem implementation {alg : Network → Algorithm}
    (impl : Implementation D (Network.views D S s) P s alg) :
    Implementation D (views D S (select s)) P (select s) (alg ∘ network) :=
  ⟨fun A => impl.joint A.network,fun A => impl.time A.network⟩

structure Security (P : BitProtocol) (q : Device → Hardware) : Prop where
  exact : ∀ A, Equivalent P A (q A)
  games : ArgumentSecurity D (runs R) (views D S q) P
  readouts : RetainedView.Readouts (R := R) (views D S q) P q
  circuit : Certified D (views D S q) P q

theorem transfer (old : Network.Security D S P s) : Security D S P (select s) := by
  have zk := secure_with D S old
  obtain ⟨alg,h,_⟩ := old.circuit
  have phys := implementation D S h
  exact ⟨fun A => (equivalent_iff P A.network_eq.symm _).mpr (old.exact A.network),
    ⟨old.games.complete,(sound_iff D P).mpr old.games.sound,fun A => ⟨select s A,zk A⟩⟩,
    RetainedView.readouts_of_secure_simulator zk,⟨alg ∘ network,phys,phys.secure zk⟩⟩

end
end OwfCommit.FrontierCircuit.Device
