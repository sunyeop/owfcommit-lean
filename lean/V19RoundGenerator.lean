import V19UniformWordMachine
import V19GateStream
import V19RoundInput
import V19UniformRewind

/-! A single finite classical program generates the three physical stages
from the public input. Its emitted bits determine the register width, all
wire addresses, and both phase programs. Execution counts the parser and
the construction and use of the actual rewind word. -/
namespace OwfCommit.V19RoundGenerator
open GuessCircuitCost SimulatorCost V19UniformRewind V19UniformWordMachine V19GateStream
set_option quotPrecheck false

structure Output where
  run : Result
  block : Block
  parserSteps : ℕ

def execute (M : Machine) (J : Round) : Option Output := do
  let out ← M.run J.size (V19RoundInput.input J)
  let parsed := decodeMetered out.output
  let block ← parsed.1
  return ⟨out,block,parsed.2⟩

theorem execute_spec {M : Machine} {J : Round} {o : Output} (h : execute M J = some o) :
    M.run J.size (V19RoundInput.input J) = some o.run ∧
    decode o.run.output = some o.block ∧ o.parserSteps = (decodeMetered o.run.output).2 := by
  unfold execute at h
  cases a : M.run J.size (V19RoundInput.input J) with
  | none => simp [a] at h
  | some v =>
    cases b : decode v.output with
    | none => simp [a,b] at h
    | some block =>
      simp [a,b] at h
      subst o
      exact ⟨rfl,b,rfl⟩

def stage (b : Block) (s : Stage) : List (Step V19FiniteGateSet.gates (2^b.qubits)) :=
  match s with
  | .dilation => b.forward
  | .matchPhase => b.matchPhase
  | .zeroPhase => b.zeroPhase

def emit (b : Block) (s : Stage) : StageOutput V19FiniteGateSet.gates (2^b.qubits) :=
  ⟨stage b s,0,(stage b s).length,le_rfl⟩

structure Physical (q : ℕ) where
  word : List (V19FiniteGateSet.Address (2^q) × Bool)
  generation : ℕ
  execution : ℕ

def assembled (b : Block) : Physical b.qubits :=
  let out := assembleData b.forward b.matchPhase b.zeroPhase
  ⟨out.1,out.2,3*b.forward.length+b.matchPhase.length+b.zeroPhase.length⟩

@[simp] theorem assembled_word (b : Block) : (assembled b).word =
    b.forward ++ b.matchPhase ++ backward b.forward ++ b.zeroPhase ++ b.forward :=
  assembleData_word ..

theorem assembled_eq (b : Block) : (assembled b).word = (generate (emit b)).word := by
  rw [assembled_word, generate_word]
  rfl

/-- The three stages are parsed once. Generated addresses are validated before
the five passes, which act on the allocated qubits from this same stream. -/
def charge (J : Round) (o : Output) : ℕ :=
  (V19RoundInput.input J).length + o.run.steps + o.parserSteps + o.block.qubits +
    (assembled o.block).generation + (assembled o.block).execution

theorem charge_le {M : Machine} {J : Round} {o : Output} (h : execute M J = some o) :
    charge J o ≤ 16*J.size^2 + 6*M.fuel J.size + 20*(M.fuel J.size+1)^2 := by
  obtain ⟨ran,parsed,time⟩ := execute_spec h
  obtain ⟨out,spent⟩ := M.run_bounds ran
  have count := (decode_size parsed).trans (out.trans spent)
  have decodeTime := (decodeMetered_bound o.run.output).trans
    (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_right (out.trans spent) 1) 2))
  have read := V19RoundInput.input_length_le J
  simp only [charge,assembled,assembleData_visits,time]
  unfold Block.size at count
  omega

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
  OwfCommit.GuessCircuitCost.PolynomialOn.mul from GuessCircuitCost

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

end OwfCommit.V19RoundGenerator
