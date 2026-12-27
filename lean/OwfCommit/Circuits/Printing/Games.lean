import OwfCommit.Circuits.Printing.Prover
import OwfCommit.Circuits.Printing.Verifier
import OwfCommit.Circuits.Ancillas.Views

/-!
# Both adversarial roles in the argument game

Real rounds use the basis-input verifier directly. The proof compares
the full joint output for the prescribed simulator on every true
sample. Soundness applies to the original physical support promise.
-/
namespace OwfCommit.PrintedCircuit.Static

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open HamiltonianProtocol GuessCircuitCost
open CircuitModel (SameChannel)
open SZKApproximateRepeats (RoundFamily)
open SharedOpeningProgram (Hardware)
open ArgumentTheorem (ArgumentSecurity)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 3200

def programs : NativePrograms where
  Verifier := Verifier
  round V P n h g d i := V.port.wire P ⟨n,h,g,d,i⟩

def select (s : FrontierCircuit.Device → Hardware) (V : Verifier) := s V.adaptive.target

def schedule (S : RoundFamily InputSizedVerifier.native) (s : FrontierCircuit.Device → Hardware) :
    SequentialVerifier.Schedule where
  Verifier := Verifier
  Simulator := Hardware
  compile := select s
  real := SampledHonest.realRound programs
  simulated := S

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (S : RoundFamily InputSizedVerifier.native) (s : FrontierCircuit.Device → Hardware) (P : BitProtocol)

def views : RelationViewModel := CompiledViews.model D (schedule S s).model

theorem round (V : Verifier) (J : Round) (C : Cycle J.h) :
    SampledHonest.realRound programs V P J.n J.h J.graph C J.d J.i =
      SampledHonest.realRound FreshAncilla.programs V.adaptive P J.n J.h J.graph C J.d J.i := by
  change SampledHonest.realRound CircuitContinuation.programs V.port P J.n J.h J.graph C J.d J.i = _
  rw [Verifier.port_eq]
  rfl

theorem repeated (V : Verifier) (n : ℕ) (x w : Message) (d : ℕ) :
    SameChannel ((views D S s).real V P n x w d)
      ((FreshAncilla.views D S s).real V.adaptive P n x w d) := by
  refine SameChannel.real D (U := schedule S s) (V := FreshAncilla.schedule S s)
    (A := V) (B := V.adaptive) P ?_ n x w d
  intro m h g C k i
  exact fun {_} ρ => congrArg (fun I => I.branch () ρ) (round P V ⟨m,h,g,k,i⟩ C)

theorem joint (V : Verifier) (M : Hardware) (n : ℕ) (X : TrueSample R) :
    (views D S s).views P V M n X =
      (FreshAncilla.views D S s).views P V.adaptive M n X :=
  SameChannel.views (U := views D S s) (V := FreshAncilla.views D S s)
    V V.adaptive M M P n X (repeated D S s P V n X.statement X.witness X.privateDim)
    (fun _ => rfl)

theorem secure_with (old : FreshAncilla.Security D S s P) :
    SourceSimulator.SecureWith (R := R) (views D S s) P (select s) := by
  intro V c k
  obtain ⟨ε,p,h⟩ := old.readouts V.adaptive c k
  refine ⟨ε,p,fun n X len => ?_⟩
  rw [joint D S s P]
  exact (h n X len).1

theorem security (old : FreshAncilla.Security D S s P) :
    ArgumentSecurity D (runs R) (views D S s) P := by
  refine ⟨old.games.complete,?_,fun V => ⟨select s V,secure_with D S s P old V⟩⟩
  intro A
  change Prover R at A
  rw [Prover.installed D P A]
  exact old.games.sound A.install.target

end
end OwfCommit.PrintedCircuit.Static
