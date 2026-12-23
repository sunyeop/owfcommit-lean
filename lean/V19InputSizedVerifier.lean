import V19AdaptiveRoundCompilation

/-! A fixed adaptive verifier with a polynomial clock in the round input
size. The gate and observer interpreters receive the original query bytes. -/
namespace OwfCommit.V19InputSizedVerifier

open ClassicalInteraction GuessCircuitCost VerifiedSimulation V19AdaptiveVerifierQuery
open V19UniformWordMachine (Machine)
open V19AdaptiveVerifierProgram (Program)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Reuse the exact finite tables at the given public round size. The
guarded observer adds one to its coefficient, so its raw clock subtracts
that one when fixing the new degree to zero. -/
def reclock (A : Program) (size : ℕ) : Program where
  gates := ⟨A.gates.program,A.gates.fuel size,0⟩
  observer := ⟨A.observer.program,(V19UniformSender.observer A).fuel size - 1,0⟩

@[simp] theorem gate_program (A : Program) (size : ℕ) :
    (reclock A size).gates.program = A.gates.program := rfl

@[simp] theorem observer_program (A : Program) (size : ℕ) :
    (V19UniformSender.observer (reclock A size)).program = (V19UniformSender.observer A).program := rfl

@[simp] theorem gate_fuel (A : Program) (size n : ℕ) :
    (reclock A size).gates.fuel n = A.gates.fuel size := by
  simp [reclock,Machine.fuel]

private theorem observer_fuel_positive (A : Program) (size : ℕ) :
    0 < (V19UniformSender.observer A).fuel size := by
  simp only [V19UniformSender.observer,V19SharedOpeningProgram.guarded,Machine.fuel]
  positivity

@[simp] theorem observer_fuel (A : Program) (size n : ℕ) :
    (V19UniformSender.observer (reclock A size)).fuel n = (V19UniformSender.observer A).fuel size := by
  have pos := observer_fuel_positive A size
  change ((V19UniformSender.observer A).fuel size - 1 + 1) * (n+1)^0 = _
  simp only [pow_zero,Nat.mul_one]
  omega

@[simp] theorem gate_run (A : Program) (size n : ℕ) (query : Message) :
    (reclock A size).gates.run n query = A.gates.run size query := by
  simp only [Machine.run,gate_program,gate_fuel]

@[simp] theorem observer_run (A : Program) (size n : ℕ) (query : Message) :
    (V19UniformSender.observer (reclock A size)).run n query = (V19UniformSender.observer A).run size query := by
  simp only [Machine.run,observer_program,observer_fuel]

theorem load_eq (A : Program) (q : Query) :
    V19AdaptiveVerifierProgram.load (reclock A q.round.size) q =
      V19SharedOpeningProgram.adaptive A q.round.size q.round.d q.encode := by
  simp only [V19AdaptiveVerifierProgram.load,V19SharedOpeningProgram.adaptive,gate_run]

private theorem observe_value (M : Machine) (n : ℕ) (query : Message) :
    (V19SharedOpening.observe M n query).val =
      ((M.run n query).map V19UniformWordMachine.Result.output).getD [] := by
  unfold V19SharedOpening.observe
  split <;> simp_all

theorem measure_eq (A : Program) (q : Query) (W : V19SharedOpening.Word q.round.d q.round.d) :
    V19AdaptiveVerifierProgram.measure (reclock A q.round.size) q W =
      W.send (V19UniformSender.observer A) q.round.size (true::q.encode) := by
  unfold V19AdaptiveVerifierProgram.measure V19SharedOpening.Word.send
  congr 1
  funext i
  unfold V19SharedOpening.report
  congr 1
  simp only [observe_value,observer_run]

def native : NativePrograms where
  Verifier := Program
  round A P n h G d i :=
    let J : Round := ⟨n,h,G,d,i⟩
    V19AdaptiveVerifierProgram.wire (reclock A J.size) P J

def matchedTree (A : Program) (P : BitProtocol) (J : Round) : V19AdaptivePath.Tree Bool J.d :=
  V19AdaptiveVerifierTree.matchedTree (reclock A J.size) P J

theorem matchedTree_branch (A : Program) (P : BitProtocol) (J : Round) {r : ℕ}
    (z : Bool) (ρ : JointOperator J.d r) : (matchedTree A P J).apply z ρ =
      (native.matchedInstrument A P J.n J.h J.graph J.d J.i).branch z ρ :=
  V19AdaptiveVerifierTree.matchedTree_branch (reclock A J.size) P J z ρ

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : V19PublicKey.Index F) (f : FunctionFamily d)

def compactPrograms : V19TrafficArgument.Verifiers :=
  V19CompactVerifier.Programs.ofWire (V19TrafficCalendar.codec I.wire f)
    (V19TrafficArgument.incoming I f) native

@[simp] theorem compact_toWire :
    (compactPrograms I f).toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f) = native :=
  V19CompactVerifier.Programs.toWire_ofWire _ _ _

theorem compact_matched (A : Program) (P : BitProtocol) (J : Round) :
    (((compactPrograms I f).toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)).matchedInstrument
      A P J.n J.h J.graph J.d J.i) = native.matchedInstrument A P J.n J.h J.graph J.d J.i :=
  congrArg (fun W : WireLogic P J.n J.h J.d => (W.replies J.graph).samplerInstrument J.graph)
    (V19CompactVerifier.WireLogic.toWire_ofWire (V19TrafficCalendar.codec I.wire f J.n)
      (V19TrafficArgument.incoming I f J.n) (V19AdaptiveVerifierProgram.wire (reclock A J.size) P J))

local notation "wire" => (compactPrograms I f).toWire
  (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)
local notation "protocol" => V19PublicTheorem.protocol I.wire f

def compactTree (A : (wire).Verifier) (J : Round) : V19AdaptivePath.Tree Bool J.d := matchedTree A protocol J

theorem compact_accuracy (G : V19MeasuredSimulator.Generated wire)
    (code : V19AdaptiveRoundCompilation.ByCalls (compactTree I f) G) :
    V19MatchedColumnSimulator.Approximates protocol G :=
  V19AdaptiveRoundCompilation.approximates protocol (compactTree I f) G
    (fun A J ρ => by
      rw [compact_matched I f A protocol J]
      exact (matchedTree_branch A protocol J true ρ).symm) code

end
end OwfCommit.V19InputSizedVerifier
