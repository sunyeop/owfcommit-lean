import OwfCommit.Circuits.Printing.Driver
import OwfCommit.Circuits.Frontier.Simulation

/-!
# Executing the recovered tape at a private register width

The reader takes the public number of live wires. The only other input
is a string. In particular the amount of discarded workspace is recovered
from the tape, not supplied by an implementation witness.
-/
namespace OwfCommit.PrintedCircuit

open ClassicalInteraction GuessCircuitCost Cslib.Quantum
open CanonicalCircuit (Packet readCircuit readCircuit_eq)
open CircuitSimulator (Algorithm publicInput extent input_poly)
open CircuitSimulatorTrace (wires)
open FrontierCircuit (placedArray)
open UniformTuringMachine (Polynomial)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 770000
set_option maxRecDepth 2600

abbrev Body (p : ℕ) := Σ w, Circuit (p+w+2)

def align (p : ℕ) (C : Σ q, Circuit q) : Option (Body p) :=
  if h : p+2 ≤ C.1 then
    let w := C.1 - (p+2)
    let eq : C.1 = p+w+2 := by dsimp [w]; omega
    some ⟨w,cast (congrArg Circuit eq) C.2⟩
  else none

theorem align_eq (p w : ℕ) (C : Circuit (p+w+2)) :
    align p ⟨p+w+2,C⟩ = some ⟨w,C⟩ := by
  unfold align
  simp only [show p+2 ≤ p+w+2 by omega,dite_eq_left]
  have diff : (p+w+2) - (p+2) = w := by omega
  apply congrArg some
  apply Sigma.ext diff
  exact cast_heq (congrArg Circuit (show p+w+2 = p+((p+w+2)-(p+2))+2 by omega)) C

def body (p : ℕ) (s : Message) := (readCircuit s).bind (align p)

def execute (p : ℕ) (s : Message) : Option (Instrument Unit (2^p)) :=
  (body p s).map fun C => FrontierCircuit.Simulation.run p C.1 C.2

variable (B : Algorithm)

def tape (J : Round) := emit B.driver (publicInput J)

theorem placed (J : Round) :
    readCircuit (tape B J) = some ⟨B.qubits J,placedArray (B.array J)⟩ := by
  rw [tape,emit,described _ B.uniform,readCircuit_eq,CanonicalCircuit.decode_code,
    Option.map_some,Packet.placed,Packet.circuit_eq]
  rfl

theorem extract (J : Round) : body (wires J.d) (tape B J) =
    some ⟨B.work J,placedArray (B.array J)⟩ := by
  rw [body,placed,Option.bind_some]
  exact align_eq _ _ _

theorem exact (J : Round) :
    execute (wires J.d) (tape B J) = some (B.runRound J) := by
  rw [execute,extract,Option.map_some,FrontierCircuit.Simulation.run_eq]
  rfl

theorem joint (J : Round) {r : ℕ} (ρ : JointOperator (2^wires J.d) r) :
    (execute (wires J.d) (tape B J)).map (fun I => I.branch () ρ) =
      some ((B.runRound J).branch () ρ) := by rw [exact]; rfl

theorem polynomial : Poly Round.size (fun J => (tape B J).length) :=
  (size B.driver).compose input_poly

end
end OwfCommit.PrintedCircuit
