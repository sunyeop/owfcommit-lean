import OwfCommit.Circuits.Simulation.SimulatorMask
import OwfCommit.Simulation.MeasuredBranchSimulator
import OwfCommit.Machines.InstructionReading.Reverse

/-!
# Generation and padding of the actual five-pass simulator

The public input contains the unary size and the old binary round record.
Only its public size sets the number of sweeps. A single algorithm builds
the complete command stream, including the reversed adjoint pass, from
the compiler output. The mask construction below does not read any state.
-/
namespace OwfCommit.CircuitSimulator

open GuessCircuitCost VerifiedSimulation MeasuredSimulator
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmPair
open WordAlgorithmJoin (digits number)
open VerifierInputList (Commands)
open VerifierInputWalk (Steps)
open GateStream (rawStep)
open CircuitGates (Circuit place)
open CircuitSimulatorMask (Access request)
open UniformInverter (blockWord)
open FiniteGateSet (Local)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A : NativePrograms} (G : Generated A) (V : A.Verifier)

def publicInput (J : Round) : Message := pack J.size (RoundInput.input J)

abbrev extent (J : Round) := (publicInput J).length

theorem input_size (J : Round) : J.size ≤ extent J := by
  rw [extent,publicInput,pack_len]
  omega

theorem input_poly : Poly Round.size extent := by
  have base := self Round.size
  refine (base.add (((const Round.size 16).mul (base.pow 2)).add (const Round.size 1))).mono ?_
  intro J
  rw [extent,publicInput,pack_len]
  exact Nat.add_le_add_left (Nat.succ_le_succ (RoundInput.input_length_le J)) _

theorem public_size : Computes extent publicInput (digits Round.size) :=
  WordAlgorithmPair.head (a := Round.size) (v := RoundInput.input) (self extent)

theorem public_record : Computes extent publicInput RoundInput.input :=
  WordAlgorithmPair.tail (a := Round.size) (v := RoundInput.input) (self extent)

abbrev width (J : Round) := (G.program V J).q

def depth (J : Round) := 3 * (G.compiler V).machine.fuel J.size

def code (J : Round) : Steps (width G V J) := blockWord .rewind (G.program V J).block

def circuit (J : Round) : Circuit (width G V J) := place (depth G V J) (code G V J)

theorem code_assembled (J : Round) :
    code G V J = (RoundGenerator.assembled (G.program V J).block).word := by
  rw [code,UniformInverter.blockWord_rewind,RoundGenerator.assembled_word]

theorem fields :
    VerifierInputBlock.Fields extent publicInput (fun J => (G.program V J).block) := by
  have all : Fits extent publicInput := self _
  have calculated := (WordAlgorithmTotal.machine all (G.compiler V).machine
    public_record public_size).2.1
  apply VerifierInputBlock.typed all calculated
  intro J
  obtain ⟨ran,parsed,_⟩ := RoundGenerator.execute_spec ((G.compiler V).ran J)
  rw [WordAlgorithmTotal.output,ran,Option.map_some,Option.getD_some,parsed,G.emitted]

theorem width_computes : Computes extent publicInput (digits (width G V)) :=
  (fields G V).qubits

theorem depth_computes : Computes extent publicInput (digits (depth G V)) := by
  have all : Fits extent publicInput := self _
  let M := (G.compiler V).machine
  exact WordAlgorithmMul.times all (number all 3)
    (WordAlgorithmMul.fuel all public_size M.coefficient M.degree)

theorem commands :
    Commands extent publicInput (fun J => (code G V J).map rawStep) :=
  InstructionReaderReverse.commands .rewind (self extent) (fields G V)

theorem access : Access extent publicInput (circuit G V) :=
  CircuitSimulatorMask.access_of_commands (w := code G V) (depth G V) (commands G V)

theorem code_fits (J : Round) :
    (code G V J).length + width G V J ≤ depth G V J := by
  obtain ⟨ran,parsed,_⟩ := RoundGenerator.execute_spec ((G.compiler V).ran J)
  obtain ⟨out,steps⟩ := (G.compiler V).machine.run_bounds ran
  rw [G.emitted] at parsed
  exact (UniformInverter.blockWord_length_le .rewind (G.program V J).block).trans
    (Nat.mul_le_mul_left 3 ((GateStream.decode_size parsed).trans (out.trans steps)))

theorem word_eq (J : Round) : (circuit G V J).word = code G V J :=
  CircuitGates.place_word _ _ ((Nat.le_add_right ..).trans (code_fits G V J))

theorem matrix_eq (J : Round) :
    (circuit G V J).matrix = SimulatorCost.run (code G V J) := by
  rw [← CircuitGates.Circuit.exact_run,word_eq]

theorem depth_poly : Poly Round.size (depth G V) :=
  (const _ 3).mul ((self Round.size).fuel (G.compiler V).machine)

theorem width_poly : Poly Round.size (width G V) :=
  (depth_poly G V).mono fun J => (Nat.le_add_left ..).trans (code_fits G V J)

/-- Includes all inactive locations. -/
theorem locations_poly : Poly Round.size (fun J => (circuit G V J).size) :=
  ((depth_poly G V).mul
    ((const _ 10).mul (((width_poly G V).add (const _ 1)).pow 3))).mono
      fun J => (circuit G V J).size_le

def querySize (J : Round) := depth G V J + 2*extent J + 3*width G V J + 6

theorem query_bound (J : Round) (k : Fin (circuit G V J).depth)
    (g : Local (width G V J)) (b : Bool) :
    (request (publicInput J) k.val g b).length ≤ querySize G V J :=
  (CircuitSimulatorMask.request_length _ _ _ _).trans
    (by have h : k.val < depth G V J := k.isLt
        unfold querySize extent
        omega)

theorem query_poly : Poly Round.size (querySize G V) :=
  (((depth_poly G V).add ((const _ 2).mul input_poly)).add
    ((const _ 3).mul (width_poly G V))).add (const _ 6)

end OwfCommit.CircuitSimulator
