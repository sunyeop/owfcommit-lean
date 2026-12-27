import OwfCommit.Machines.UniformWordMachine
import OwfCommit.Circuits.Gates.GateStream
import OwfCommit.Arguments.Verifiers.RoundInput
import OwfCommit.Simulation.UniformRewind

/-!
# Generating and charging a simulator round

A fixed transducer emits a forward circuit and two phase operations. After parsing the
three lists, the interpreter builds a rewind circuit using the forward gates twice and
their adjoints once.
-/
namespace OwfCommit.RoundGenerator
open GuessCircuitCost SimulatorCost UniformRewind UniformWordMachine GateStream
set_option quotPrecheck false

/-- A successful transducer run together with its checked circuit block and parsing cost. -/
structure Output where
  run : Result
  block : Block
  parserSteps : ℕ

/-- Generate and decode the circuit from the public round input. Either a timeout or a
malformed block gives `none`. -/
def execute (M : Machine) (J : Round) : Option Output := do
  let out ← M.run J.size (RoundInput.input J)
  let parsed := decodeMetered out.output
  let block ← parsed.1
  return ⟨out,block,parsed.2⟩

/-- A successful execution identifies the generator run, the decoded circuit and the
parser's step count. -/
theorem execute_spec {M : Machine} {J : Round} {o : Output} (h : execute M J = some o) :
    M.run J.size (RoundInput.input J) = some o.run ∧
    decode o.run.output = some o.block ∧ o.parserSteps = (decodeMetered o.run.output).2 := by
  unfold execute at h
  cases a : M.run J.size (RoundInput.input J) with
  | none => simp [a] at h
  | some v =>
    cases b : decode v.output with
    | none => simp [a,b] at h
    | some block =>
      simp [a,b] at h
      subst o
      exact ⟨rfl,b,rfl⟩

def stage (b : Block) (s : Stage) : List (Step FiniteGateSet.gates (2^b.qubits)) :=
  match s with
  | .dilation => b.forward
  | .matchPhase => b.matchPhase
  | .zeroPhase => b.zeroPhase

def emit (b : Block) (s : Stage) : StageOutput FiniteGateSet.gates (2^b.qubits) :=
  ⟨stage b s,0,(stage b s).length,le_rfl⟩

structure Physical (q : ℕ) where
  word : List (FiniteGateSet.Address (2^q) × Bool)
  generation : ℕ
  execution : ℕ

/-- Build the five passes from the parsed lists and count both assembly work and executed
gates. -/
def assembled (b : Block) : Physical b.qubits :=
  let out := assembleData b.forward b.matchPhase b.zeroPhase
  ⟨out.1,out.2,3*b.forward.length+b.matchPhase.length+b.zeroPhase.length⟩

@[simp] theorem assembled_word (b : Block) : (assembled b).word =
    b.forward ++ b.matchPhase ++ backward b.forward ++ b.zeroPhase ++ b.forward :=
  assembleData_word ..

theorem assembled_eq (b : Block) : (assembled b).word = (generate (emit b)).word := by
  rw [assembled_word, generate_word]
  rfl

/-- Count the input, generation, parsing, register allocation, list assembly and gate
execution for a round. -/
def charge (J : Round) (o : Output) : ℕ :=
  (RoundInput.input J).length + o.run.steps + o.parserSteps + o.block.qubits +
    (assembled o.block).generation + (assembled o.block).execution

theorem charge_le {M : Machine} {J : Round} {o : Output} (h : execute M J = some o) :
    charge J o ≤ 16*J.size^2 + 6*M.fuel J.size + 20*(M.fuel J.size+1)^2 := by
  obtain ⟨ran,parsed,time⟩ := execute_spec h
  obtain ⟨out,spent⟩ := M.run_bounds ran
  have count := (decode_size parsed).trans (out.trans spent)
  have decodeTime := (decodeMetered_bound o.run.output).trans
    (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_right (out.trans spent) 1) 2))
  have read := RoundInput.input_length_le J
  simp only [charge,assembled,assembleData_visits,time]
  unfold Block.size at count
  omega

/-- One fixed machine must emit a valid block for every public round. -/
structure Compiler where
  machine : Machine
  completes : ∀ J : Round, (execute machine J).isSome = true

def Compiler.result (S : Compiler) (J : Round) : Output :=
  (execute S.machine J).get (S.completes J)

theorem Compiler.ran (S : Compiler) (J : Round) : execute S.machine J = some (S.result J) :=
  (Option.some_get _).symm

open private OwfCommit.GuessCircuitCost.PolynomialOn OwfCommit.GuessCircuitCost.PolynomialOn.self
  OwfCommit.GuessCircuitCost.PolynomialOn.mono OwfCommit.GuessCircuitCost.PolynomialOn.compose
  OwfCommit.GuessCircuitCost.PolynomialOn.constant OwfCommit.GuessCircuitCost.PolynomialOn.add
  OwfCommit.GuessCircuitCost.PolynomialOn.mul from OwfCommit.Binding.GuessCircuitCost

/-- For each compiler one polynomial in the public round size bounds the full charge at
every input. -/
theorem Compiler.polynomial (S : Compiler) : ∃ c k : ℕ, ∀ J, charge J (S.result J) ≤ c*J.size^k := by
  let M := S.machine
  have pos (J : Round) : 1 ≤ J.size := by simp [Round.size,SimulatorCost.size]
  have self := OwfCommit.GuessCircuitCost.PolynomialOn.self Round.size
  have const := OwfCommit.GuessCircuitCost.PolynomialOn.constant Round.size
  have inc := OwfCommit.GuessCircuitCost.PolynomialOn.add pos self (const 1)
  have fuel : OwfCommit.GuessCircuitCost.PolynomialOn Round.size (fun J => M.fuel J.size) :=
    OwfCommit.GuessCircuitCost.PolynomialOn.compose inc ⟨M.coefficient,M.degree,fun _ => le_rfl⟩
  have incFuel := OwfCommit.GuessCircuitCost.PolynomialOn.add pos fuel (const 1)
  have square := OwfCommit.GuessCircuitCost.PolynomialOn.mul self self
  have parseSquare := OwfCommit.GuessCircuitCost.PolynomialOn.mul incFuel incFuel
  have budget := OwfCommit.GuessCircuitCost.PolynomialOn.add pos
    (OwfCommit.GuessCircuitCost.PolynomialOn.add pos
      (OwfCommit.GuessCircuitCost.PolynomialOn.mul (const 16) square)
      (OwfCommit.GuessCircuitCost.PolynomialOn.mul (const 6) fuel))
    (OwfCommit.GuessCircuitCost.PolynomialOn.mul (const 20) parseSquare)
  apply OwfCommit.GuessCircuitCost.PolynomialOn.mono budget
  intro J
  simpa only [pow_two] using charge_le (S.ran J)

end OwfCommit.RoundGenerator
