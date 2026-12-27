import OwfCommit.Circuits.AdaptiveControl.AdaptiveRoundCompilation

/-!
# Adaptive verification with a clock based on the public round size

The gate generator and observer use fixed instruction tables. Their bounds depend on the
public input size for the round. Replacing the clock leaves the serialized query and
sequence of instructions intact.
-/
namespace OwfCommit.InputSizedVerifier

open ClassicalInteraction GuessCircuitCost VerifiedSimulation AdaptiveVerifierQuery
open UniformWordMachine (Machine)
open AdaptiveVerifierProgram (Program)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Reuse the exact finite tables at the given public round size. The
guarded observer adds one to its coefficient, so its raw clock subtracts
that one when fixing the new degree to zero. -/
def reclock (A : Program) (size : ℕ) : Program where
  gates := ⟨A.gates.program,A.gates.fuel size,0⟩
  observer := ⟨A.observer.program,(SenderMachine.observer A).fuel size - 1,0⟩

@[simp] theorem gate_program (A : Program) (size : ℕ) :
    (reclock A size).gates.program = A.gates.program := rfl

@[simp] theorem observer_program (A : Program) (size : ℕ) :
    (SenderMachine.observer (reclock A size)).program = (SenderMachine.observer A).program := rfl

@[simp] theorem gate_fuel (A : Program) (size n : ℕ) :
    (reclock A size).gates.fuel n = A.gates.fuel size := by
  simp [reclock,Machine.fuel]

private theorem observer_fuel_positive (A : Program) (size : ℕ) :
    0 < (SenderMachine.observer A).fuel size := by
  simp only [SenderMachine.observer,SharedOpeningProgram.guarded,Machine.fuel]
  positivity

@[simp] theorem observer_fuel (A : Program) (size n : ℕ) :
    (SenderMachine.observer (reclock A size)).fuel n = (SenderMachine.observer A).fuel size := by
  have pos := observer_fuel_positive A size
  change ((SenderMachine.observer A).fuel size - 1 + 1) * (n+1)^0 = _
  simp only [pow_zero,Nat.mul_one]
  omega

@[simp] theorem gate_run (A : Program) (size n : ℕ) (query : Message) :
    (reclock A size).gates.run n query = A.gates.run size query := by
  simp only [Machine.run,gate_program,gate_fuel]

@[simp] theorem observer_run (A : Program) (size n : ℕ) (query : Message) :
    (SenderMachine.observer (reclock A size)).run n query = (SenderMachine.observer A).run size query := by
  simp only [Machine.run,observer_program,observer_fuel]

/-- Loading under the adjusted clock agrees with running the gate generator at the public
round size. -/
theorem load_eq (A : Program) (q : Query) :
    AdaptiveVerifierProgram.load (reclock A q.round.size) q =
      SharedOpeningProgram.adaptive A q.round.size q.round.d q.encode := by
  simp only [AdaptiveVerifierProgram.load,SharedOpeningProgram.adaptive,gate_run]

private theorem observe_value (M : Machine) (n : ℕ) (query : Message) :
    (SharedOpening.observe M n query).val =
      ((M.run n query).map UniformWordMachine.Result.output).getD [] := by
  unfold SharedOpening.observe
  split <;> simp_all

/-- The measured operation uses the original observer at the same public size as the gate
generator. -/
theorem measure_eq (A : Program) (q : Query) (W : SharedOpening.Word q.round.d q.round.d) :
    AdaptiveVerifierProgram.measure (reclock A q.round.size) q W =
      W.send (SenderMachine.observer A) q.round.size (true::q.encode) := by
  unfold AdaptiveVerifierProgram.measure SharedOpening.Word.send
  congr 1
  funext i
  unfold SharedOpening.report
  congr 1
  simp only [observe_value,observer_run]

/-- Use the two finite programs to implement every round of the verifier. -/
def native : NativePrograms where
  Verifier := Program
  round A P n h G d i :=
    let J : Round := ⟨n,h,G,d,i⟩
    AdaptiveVerifierProgram.wire (reclock A J.size) P J

/-- Unfold the measured round as a tree of outcomes, labeling each leaf by whether the
challenge guess matched. -/
def matchedTree (A : Program) (P : BitProtocol) (J : Round) : AdaptivePath.Tree Bool J.d :=
  AdaptiveVerifierTree.matchedTree (reclock A J.size) P J

/-- For either match result and any reference, the tree and the round instrument give the
same subnormalized joint state. -/
theorem matchedTree_branch (A : Program) (P : BitProtocol) (J : Round) {r : ℕ}
    (z : Bool) (ρ : JointOperator J.d r) : (matchedTree A P J).apply z ρ =
      (native.matchedInstrument A P J.n J.h J.graph J.d J.i).branch z ρ :=
  AdaptiveVerifierTree.matchedTree_branch (reclock A J.size) P J z ρ

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F) (f : FunctionFamily d)

/-- Interpret the same verifier programs on the compact public message format. -/
def compactPrograms : TrafficArgument.Verifiers :=
  CompactVerifier.Programs.ofWire (TrafficCalendar.codec I.wire f)
    (TrafficArgument.incoming I f) native

@[simp] theorem compact_toWire :
    (compactPrograms I f).toWire (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f) = native :=
  CompactVerifier.Programs.toWire_ofWire _ _ _

/-- Encoding and decoding the public exchanges preserves the full instrument for the
challenge guess. -/
theorem compact_matched (A : Program) (P : BitProtocol) (J : Round) :
    (((compactPrograms I f).toWire (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)).matchedInstrument
      A P J.n J.h J.graph J.d J.i) = native.matchedInstrument A P J.n J.h J.graph J.d J.i :=
  congrArg (fun W : WireLogic P J.n J.h J.d => (W.replies J.graph).samplerInstrument J.graph)
    (CompactVerifier.WireLogic.toWire_ofWire (TrafficCalendar.codec I.wire f J.n)
      (TrafficArgument.incoming I f J.n) (AdaptiveVerifierProgram.wire (reclock A J.size) P J))

local notation "wire" => (compactPrograms I f).toWire
  (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)
local notation "protocol" => PublicTheorem.protocol I.wire f

def compactTree (A : (wire).Verifier) (J : Round) : AdaptivePath.Tree Bool J.d := matchedTree A protocol J

/-- Apply the error bound for compiled adaptive calls to the measured round of the compact
verifier. -/
theorem compact_accuracy (G : MeasuredSimulator.Generated wire)
    (code : AdaptiveRoundCompilation.ByCalls (compactTree I f) G) :
    MatchedColumnSimulator.Approximates protocol G :=
  AdaptiveRoundCompilation.approximates protocol (compactTree I f) G
    (fun A J ρ => by
      rw [compact_matched I f A protocol J]
      exact (matchedTree_branch A protocol J true ρ).symm) code

end
end OwfCommit.InputSizedVerifier
