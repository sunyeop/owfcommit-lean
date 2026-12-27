import OwfCommit.Circuits.Simulation.SimulatorDriver
import OwfCommit.Circuits.Simulation.SimulatorControl
import OwfCommit.Circuits.Simulation.SimulatorJoint
import OwfCommit.Circuits.Simulation.SimulatorPadding

/-!
# A uniform simulator on the whole padded private register

An algorithm describes its qubit arrays by two NAND layout generators.
It uses the common public round record. Its denotation always discards
both outside registers. No witness, initial-state description, reference
dimension or promise of a good subspace is an argument to its execution.
-/
namespace OwfCommit.CircuitSimulator

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open SequentialSoundness VerifiedSimulation MeasuredSimulator
open WordAlgorithmGrowth CircuitGates
open CircuitSimulatorDriver (Driver Describes)
open CircuitSimulatorTrace (wires Realizes)
open SZKApproximateRepeats (schedule)
open CircuitBorn (widen widen_length widen_raw)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

structure Algorithm where
  work : Round → ℕ
  array : ∀ J, Circuit (wires J.d + work J + 2)
  driver : Driver
  uniform : Describes driver publicInput array
  fixed : ∀ J K, extent J = extent K →
    wires J.d + work J + 2 = wires K.d + work K + 2 ∧ (array J).depth = (array K).depth

namespace Algorithm

variable (B : Algorithm)

abbrev qubits (J : Round) := wires J.d + B.work J + 2

def runRound (J : Round) : Instrument Unit (2^wires J.d) :=
  CircuitSimulatorTrace.instrument (p := wires J.d) (w := B.work J) (B.array J)

def graph (n h : ℕ) (g : Graph h) (d : ℕ) : Instrument Unit (2^wires d) :=
  SequentialVerifier.sequence
    (List.ofFn fun i : Fin (logSquaredRounds n) => B.runRound ⟨n,h,g,d,i⟩)

def time (J : Round) := extent J + B.driver.charge (publicInput J) (B.array J)

def clock (n h : ℕ) (g : Graph h) (d : ℕ) : ℕ :=
  ∑ i : Fin (logSquaredRounds n), B.time ⟨n,h,g,d,i⟩

/-- Even without assuming a size bound, the generator must actually
write the width and the number of sweeps in unary. -/
theorem shape_le (J : Round) :
    B.qubits J + (B.array J).depth + 1 ≤ B.driver.shape.generator.fuel (extent J) := by
  let D := B.driver.shape
  let L := D.layout (extent J)
  have wires : L.capacity+1 ≤ L.wireCount :=
    (show L.capacity+1 = ∑ _ : Fin (L.capacity+1), (1 : ℕ) by simp).le.trans
      (Finset.sum_le_sum fun _ _ => Nat.succ_pos _)
  have read (w : Message) : (CircuitNP.decode w).length ≤ w.length := by
    have drop (v : Message) : (v.dropWhile (fun a => !a)).length ≤ v.length := by
      induction v with
      | nil => exact le_rfl
      | cons a v ih =>
        cases a
        · exact ih.trans (Nat.le_succ _)
        · exact le_rfl
    unfold CircuitNP.decode
    rw [List.length_reverse,List.length_drop]
    exact (Nat.sub_le ..).trans ((drop w.reverse).trans_eq List.length_reverse)
  have h : (D.run (publicInput J)).length ≤ (L.run (publicInput J)).length := read _
  rw [CircuitBoolean.Layout.run,List.length_ofFn] at h
  have shape : (D.run (publicInput J)).length = B.qubits J + (B.array J).depth + 1 := by
    rw [show D = B.driver.shape from rfl,B.uniform.shape,WordAlgorithmPair.pack_len]
    simp [qubits,StackProgramUnary.ones,Nat.add_assoc]
  rw [← shape]
  exact h.trans (wires.trans (D.wires_le _))

theorem time_poly : Poly Round.size B.time := by
  have p := input_poly.fuel B.driver.shape.generator
  have q : Poly Round.size B.qubits :=
    p.mono fun J => le_trans (by omega) (B.shape_le J)
  have t : Poly Round.size (fun J => (B.array J).depth) :=
    p.mono fun J => le_trans (by omega) (B.shape_le J)
  exact input_poly.add (B.driver.polynomial (C := B.array) input_poly q t)

/-- Sum the worst-case circuit charges over the prescribed repetitions. -/
theorem clock_poly : ∃ c k : ℕ, ∀ n h g d,
    B.clock n h g d ≤ c * SimulatorCost.size n h d ^ k := by
  obtain ⟨a,k,H⟩ := B.time_poly
  refine ⟨a*2^k,2+k,fun n h g d => ?_⟩
  let t := SimulatorCost.size n h d
  have lower : n+1 ≤ t := by unfold t SimulatorCost.size; omega
  have more : t+1 ≤ 2*t := by omega
  have rounds := (logSquaredRounds_le n).trans (Nat.pow_le_pow_left lower 2)
  calc
    B.clock n h g d ≤ ∑ _i : Fin (logSquaredRounds n), a*(t+1)^k :=
      Finset.sum_le_sum fun i _ => H ⟨n,h,g,d,i⟩
    _ = logSquaredRounds n * (a*(t+1)^k) := by simp
    _ ≤ t^2 * (a*(2*t)^k) :=
      Nat.mul_le_mul rounds (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left more _))
    _ = a*2^k*t^(2+k) := by rw [pow_add,mul_pow]; ring

end Algorithm

variable {A : NativePrograms} (G : Generated A) (V : A.Verifier)

def budget (n : ℕ) := 3 * (G.compiler V).machine.fuel n

def work (J : Round) := budget G V (extent J) - (wires J.d + 2)

abbrev physical (J : Round) := wires J.d + work G V J + 2

theorem depth_le (J : Round) : depth G V J ≤ budget G V (extent J) :=
  Nat.mul_le_mul_left 3 (StackProgramCompose.monotone (G.compiler V).machine (input_size J))

theorem width_le (J : Round) : width G V J ≤ budget G V (extent J) :=
  (Nat.le_add_left ..).trans ((code_fits G V J).trans (depth_le G V J))

theorem work_le (J : Round) : (G.program V J).bits ≤ work G V J := by
  have fit : wires J.d + (G.program V J).bits + 2 ≤ budget G V (extent J) := width_le G V J
  unfold work
  omega

theorem physical_eq (J : Round) : physical G V J = budget G V (extent J) := by
  have fit : wires J.d + (G.program V J).bits + 2 ≤ budget G V (extent J) := width_le G V J
  unfold physical work
  omega

def array (J : Round) : Circuit (physical G V J) :=
  place (budget G V (extent J)) (widen (code G V J) ((width_le G V J).trans_eq (physical_eq G V J).symm))

theorem array_word (J : Round) :
    (array G V J).word = widen (circuit G V J).word
      ((width_le G V J).trans_eq (physical_eq G V J).symm) := by
  rw [array,word_eq,place_word]
  rw [widen_length]
  exact (Nat.le_add_right ..).trans ((code_fits G V J).trans (depth_le G V J))

theorem budget_computes :
    Computes extent publicInput (digits fun J => budget G V (extent J)) := by
  have all : WordAlgorithmCalc.Fits extent publicInput := self _
  let M := (G.compiler V).machine
  exact WordAlgorithmMul.times all (WordAlgorithmJoin.number all 3)
    (WordAlgorithmMul.fuel all (WordAlgorithmLength.length all) M.coefficient M.degree)

theorem uniform_array : CircuitSimulatorMask.Access extent publicInput (array G V) := by
  unfold array
  apply CircuitSimulatorMask.access_of_commands
  simp only [widen_raw]
  exact commands G V

theorem driver_exists :
    ∃ D : Driver, Describes D publicInput (array G V) := by
  have Q : Computes extent publicInput (digits (physical G V)) :=
    (budget_computes G V).output (fun J => by simp only [digits,physical_eq])
  exact CircuitSimulatorDriver.generate Q (budget_computes G V)
    (CircuitSimulatorMask.Access.uniform (uniform_array G V))

def compile : Algorithm where
  work := work G V
  array := array G V
  driver := Classical.choose (driver_exists G V)
  uniform := Classical.choose_spec (driver_exists G V)
  fixed J K h := by
    change physical G V J = physical G V K ∧ budget G V (extent J) = budget G V (extent K)
    rw [physical_eq,physical_eq,h]
    exact ⟨rfl,rfl⟩

theorem initialized (J : Round) :
    let W := G.program V J
    let C := W.circuit (G.valid V J)
    (circuit G V J).matrix * (W.E * C.Z) = W.E * C.rewind := by
  simp only [matrix_eq,code_assembled]
  exact (G.program V J).rewind (G.valid V J)

theorem round_exact (P : BitProtocol) (J : Round) :
    Realizes ((compile G V).runRound J)
      (MeasuredBranchSimulator.rounds P G V P J.n J.h J.graph J.d J.i) := by
  simp only [MeasuredBranchSimulator.rounds,ite_true]
  intro r ρ
  rw [Algorithm.runRound,CircuitSimulatorTrace.branch_widen
    (circuit G V J) ((compile G V).array J) (work_le G V J) (array_word G V J)]
  exact CircuitSimulatorTrace.realizes (G.program V J) (G.valid V J)
    (circuit G V J) (initialized G V J) ρ

theorem graph_exact (P : BitProtocol) (n h : ℕ) (g : Graph h) (d : ℕ) :
    Realizes ((compile G V).graph n h g d)
      ((schedule A (MeasuredBranchSimulator.rounds P G)).model.simulated V P n h g d) :=
  Realizes.ofFn
    (B := fun i => (compile G V).runRound ⟨n,h,g,d,i⟩)
    (I := MeasuredBranchSimulator.rounds P G V P n h g d)
    fun i => round_exact G V P ⟨n,h,g,d,i⟩

theorem polynomial : SimulatorCost.Polynomial (compile G) Algorithm.clock :=
  fun W => (compile G W).clock_poly

theorem source_polynomial {K R} (D : ArgumentReduction.WitnessPreservingReduction K R) :
    SourceSimulator.Polynomial (compile G) (SourceSimulator.registerClock D Algorithm.clock).time :=
  (SourceSimulator.registerClock D Algorithm.clock).polynomial (polynomial G)

end
end OwfCommit.CircuitSimulator
