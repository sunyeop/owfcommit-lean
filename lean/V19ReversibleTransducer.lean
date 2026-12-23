import V19ReversibleTransducerIO
import V19ReversibleTransducerSchedule
import V19CHVStartupWirePadding

/-! Run the actual bounded Boolean word machine coherently. The circuit copies
its answer into the output register and restores all work registers. -/
namespace OwfCommit.V19ReversibleTransducer

open SimulatorCost V19FiniteGateSet V19UniformWordMachine
open V19OpeningControlledGate (Word)
open V19ReversibleTransducerStep (width encode Fits)
open V19ReversibleTransducerIO (inputCode resultCode resultWidth decodeResult)
open V19ReversibleTransducerSemantics (Snapshot)
open V19ReversibleTransducerSchedule (Network size initialBits)
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def network (P : Program) (inputWidth cap : ℕ) : Network (2*inputWidth) (width P cap) (resultWidth cap) :=
  ⟨V19ReversibleTransducerIO.initialize P inputWidth cap,
    V19ReversibleTransducerStep.clauses P cap, V19ReversibleTransducerIO.result P cap⟩

abbrev qubits (P : Program) (inputWidth fuel : ℕ) : ℕ :=
  size (2*inputWidth) (width P (inputWidth+fuel)) (resultWidth (inputWidth+fuel)) fuel

def compile (P : Program) (inputWidth fuel : ℕ) : Word (qubits P inputWidth fuel) :=
  V19ReversibleTransducerSchedule.compile (network P inputWidth (inputWidth+fuel)) fuel

/-- Run the fixed machine at its prescribed polynomial clock. -/
def compileMachine (M : Machine) (n inputWidth : ℕ) : Word (qubits M.program inputWidth (M.fuel n)) :=
  compile M.program inputWidth (M.fuel n)

/-- Basis encoding of the original read-only input, result target and blank work registers. -/
def registers (P : Program) (inputWidth fuel : ℕ) (input : List Bool)
    (output : Bits (resultWidth (inputWidth+fuel))) : Bits (qubits P inputWidth fuel) :=
  initialBits (inputCode inputWidth input) output

private theorem encoded_trace (P : Program) (inputWidth fuel : ℕ) (input : List Bool)
    (inputFits : input.length ≤ inputWidth) (t : ℕ) (clock : t ≤ fuel) :
    let N := network P inputWidth (inputWidth+fuel)
    (V19ReversibleTransducerSchedule.advanceBits N)^[t]
        (V19ReversibleTransducerSchedule.computed N (inputCode inputWidth input)) =
      encode P (inputWidth+fuel) ((Snapshot.tick P)^[t] (Snapshot.start P input)) := by
  dsimp only
  induction t with
  | zero => exact V19ReversibleTransducerIO.initialize_exact P inputWidth _ input inputFits
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
    have fits : Fits P (inputWidth+fuel) ((Snapshot.tick P)^[t] (Snapshot.start P input)) := by
      intro k
      have h := (Snapshot.iterate_bounds P t input).1 k
      change (((Snapshot.tick P)^[t] (Snapshot.start P input)).cells[k.val]'k.isLt).length ≤ _
      omega
    exact V19ReversibleTransducerStep.stepBits_encode P _ _ fits

theorem decodedBits_eq_run (P : Program) (inputWidth fuel : ℕ) (input : List Bool)
    (inputFits : input.length ≤ inputWidth) :
    V19ReversibleTransducerSchedule.decodedBits (network P inputWidth (inputWidth+fuel)) fuel
      (inputCode inputWidth input) = resultCode (inputWidth+fuel) (P.run fuel input) := by
  unfold V19ReversibleTransducerSchedule.decodedBits
  rw [encoded_trace P inputWidth fuel input inputFits fuel le_rfl, ← Snapshot.result_run]
  exact V19ReversibleTransducerIO.result_exact P _ _

/-- Pack and decode the whole result, including the exact elapsed time. -/
theorem decodeResult_run (P : Program) (inputWidth fuel : ℕ) (input : List Bool)
    (inputFits : input.length ≤ inputWidth) :
    decodeResult (inputWidth+fuel)
      (V19ReversibleTransducerSchedule.decodedBits (network P inputWidth (inputWidth+fuel)) fuel
        (inputCode inputWidth input)) = P.run fuel input := by
  rw [decodedBits_eq_run P inputWidth fuel input inputFits]
  apply V19ReversibleTransducerIO.decodeResult_resultCode
  · intro out h
    have bounds := P.run_bounds h
    omega
  · intro out h
    have bounds := (P.run_bounds h).2
    omega

/-- Exact physical matrix columns, including halt, timeout and work restoration.
The result is XORed into an arbitrary existing target. -/
theorem run_entry (P : Program) (inputWidth fuel : ℕ) (input : List Bool)
    (inputFits : input.length ≤ inputWidth) (output : Bits (resultWidth (inputWidth+fuel)))
    (a : Bits (qubits P inputWidth fuel)) :
    run (compile P inputWidth fuel) (basis _ a) (basis _ (registers P inputWidth fuel input output)) =
      if a = registers P inputWidth fuel input (fun j => xor (output j)
          (resultCode (inputWidth+fuel) (P.run fuel input) j)) then 1 else 0 := by
  unfold compile registers
  rw [V19ReversibleTransducerSchedule.compile_entry,decodedBits_eq_run P inputWidth fuel input inputFits]

/-- The same exact matrix column tensored with the identity on spectator qubits.
This entrywise equality applies by linearity to superposed and entangled inputs. -/
theorem run_reference_entry (P : Program) (inputWidth fuel ref : ℕ) (input : List Bool)
    (inputFits : input.length ≤ inputWidth) (output : Bits (resultWidth (inputWidth+fuel)))
    (a : Bits (qubits P inputWidth fuel)) (u v : Fin (2^ref)) :
    let q := qubits P inputWidth fuel
    run (V19CHVStartupWirePadding.padWord ref (compile P inputWidth fuel))
        (V19CHVStartupWirePadding.pairBasis q ref (basis q a,u))
        (V19CHVStartupWirePadding.pairBasis q ref (basis q (registers P inputWidth fuel input output),v)) =
      if u = v then if a = registers P inputWidth fuel input (fun j => xor (output j)
          (resultCode (inputWidth+fuel) (P.run fuel input) j)) then 1 else 0 else 0 := by
  dsimp only
  rw [V19CHVStartupWirePadding.run_pad_entry,run_entry P inputWidth fuel input inputFits]

/-- Exact action on any finite superposition of initialized inputs, including
arbitrary correlations with the external reference. -/
theorem run_reference_superposition {I : Type*} [Fintype I] (P : Program) (inputWidth fuel ref : ℕ)
    (input : I → List Bool) (inputFits : ∀ i, (input i).length ≤ inputWidth)
    (output : I → Bits (resultWidth (inputWidth+fuel))) (reference : I → Fin (2^ref))
    (amplitude : I → ℂ) (a : Bits (qubits P inputWidth fuel)) (u : Fin (2^ref)) :
    let q := qubits P inputWidth fuel
    (∑ i, run (V19CHVStartupWirePadding.padWord ref (compile P inputWidth fuel))
        (V19CHVStartupWirePadding.pairBasis q ref (basis q a,u))
        (V19CHVStartupWirePadding.pairBasis q ref
          (basis q (registers P inputWidth fuel (input i) (output i)),reference i)) * amplitude i) =
      ∑ i, if u = reference i ∧ a = registers P inputWidth fuel (input i) (fun j => xor (output i j)
        (resultCode (inputWidth+fuel) (P.run fuel (input i)) j)) then amplitude i else 0 := by
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [run_reference_entry P inputWidth fuel ref (input i) (inputFits i)]
  split_ifs with h₁ h₂ <;> simp_all

theorem runMachine_entry (M : Machine) (n inputWidth : ℕ) (input : List Bool)
    (inputFits : input.length ≤ inputWidth) (output : Bits (resultWidth (inputWidth+M.fuel n)))
    (a : Bits (qubits M.program inputWidth (M.fuel n))) :
    run (compileMachine M n inputWidth) (basis _ a)
        (basis _ (registers M.program inputWidth (M.fuel n) input output)) =
      if a = registers M.program inputWidth (M.fuel n) input (fun j => xor (output j)
          (resultCode (inputWidth+M.fuel n) (M.run n input) j)) then 1 else 0 :=
  run_entry M.program inputWidth (M.fuel n) input inputFits output a

/-- Each stage has at most three bounded-arity clauses per control location per
wire. This bound counts individual addressed gates, including inverse gates. -/
theorem compile_length (P : Program) (inputWidth fuel : ℕ) :
    (compile P inputWidth fuel).length ≤
      2*(70*width P (inputWidth+fuel)+fuel*(70*(width P (inputWidth+fuel)*(3*(P.extraLabels+2)))))+
        70*resultWidth (inputWidth+fuel) := by
  let cap := inputWidth+fuel
  let d := width P cap
  let k := resultWidth cap
  apply V19ReversibleTransducerSchedule.compile_length
    (network P inputWidth cap) fuel d (d*(3*(P.extraLabels+2))) k
  · calc
      _ ≤ ∑ _ : Fin d, (1 : ℕ) := Finset.sum_le_sum
        (fun i _ => V19ReversibleTransducerIO.initialize_count P inputWidth cap i)
      _ = d := by simp
  · calc
      _ ≤ ∑ _ : Fin d, (3*(P.extraLabels+2)) := Finset.sum_le_sum
        (fun i _ => V19ReversibleTransducerStep.clauses_count P cap i)
      _ = d*(3*(P.extraLabels+2)) := by simp
  · calc
      _ ≤ ∑ _ : Fin k, (1 : ℕ) := Finset.sum_le_sum
        (fun i _ => V19ReversibleTransducerIO.result_count P cap i)
      _ = k := by simp
  · intro i t ht
    exact (V19ReversibleTransducerIO.initialize_arity P inputWidth cap i t ht).trans (by decide)
  · exact V19ReversibleTransducerStep.clause_width P cap
  · intro i t ht
    exact (V19ReversibleTransducerIO.result_arity P cap i t ht).trans (by decide)

private def widthCoefficient (P : Program) : ℕ := P.extraLabels+2+2*(P.extraStacks+3)

theorem quadratic_resources (P : Program) :
    ∃ spaceCoefficient gateCoefficient : ℕ, ∀ inputWidth fuel : ℕ,
      qubits P inputWidth fuel ≤ spaceCoefficient*(inputWidth+fuel+1)^2 ∧
      (compile P inputWidth fuel).length ≤ gateCoefficient*(inputWidth+fuel+1)^2 := by
  refine ⟨widthCoefficient P+7,2*(70*widthCoefficient P+
    70*(widthCoefficient P*(3*(P.extraLabels+2))))+280,?_⟩
  intro inputWidth fuel
  let w := inputWidth+fuel+1
  let c := widthCoefficient P
  let b := 3*(P.extraLabels+2)
  have positive : 0 < w := by dsimp [w]; omega
  have w2 : w ≤ w^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right w positive
  have d : width P (inputWidth+fuel) ≤ c*w := by
    have hl := Nat.le_mul_of_pos_right (P.extraLabels+2) positive
    change P.extraLabels+2+(P.extraStacks+3)*(w*2) ≤ c*w
    calc
      _ = P.extraLabels+2+(2*(P.extraStacks+3))*w := by ring
      _ ≤ (P.extraLabels+2)*w+(2*(P.extraStacks+3))*w := Nat.add_le_add_right hl _
      _ = c*w := by unfold c widthCoefficient; ring
  have rounds : fuel+1 ≤ w := by dsimp [w]; omega
  have time : fuel ≤ w := by omega
  constructor
  · have input : 2*inputWidth ≤ 2*w^2 := by
      exact Nat.mul_le_mul_left 2 ((show inputWidth ≤ w by dsimp [w]; omega).trans w2)
    have slots : (fuel+1)*width P (inputWidth+fuel) ≤ c*w^2 := by
      calc
        _ ≤ w*(c*w) := Nat.mul_le_mul rounds d
        _ = c*w^2 := by ring
    have output : resultWidth (inputWidth+fuel)+1 ≤ 5*w^2 := by
      exact (show 1+3*w+1 ≤ 5*w by omega).trans (Nat.mul_le_mul_left 5 w2)
    calc
      qubits P inputWidth fuel = 2*inputWidth+(fuel+1)*width P (inputWidth+fuel)+
          (resultWidth (inputWidth+fuel)+1) := by
        change 2*inputWidth+(fuel+1)*width P (inputWidth+fuel)+resultWidth (inputWidth+fuel)+1 = _
        omega
      _ ≤ 2*w^2+c*w^2+5*w^2 := Nat.add_le_add (Nat.add_le_add input slots) output
      _ = (c+7)*w^2 := by ring
  · have initial : 70*width P (inputWidth+fuel) ≤ (70*c)*w^2 := by
      have bound := Nat.mul_le_mul_left 70 (d.trans (Nat.mul_le_mul_left c w2))
      rwa [← Nat.mul_assoc] at bound
    have steps : fuel*(70*(width P (inputWidth+fuel)*b)) ≤ (70*(c*b))*w^2 := by
      calc
        _ ≤ w*(70*((c*w)*b)) := Nat.mul_le_mul time
          (Nat.mul_le_mul_left 70 (Nat.mul_le_mul_right b d))
        _ = (70*(c*b))*w^2 := by ring
    have readout : 70*resultWidth (inputWidth+fuel) ≤ 280*w^2 := by
      calc
        _ ≤ 70*(4*w) := Nat.mul_le_mul_left 70 (show 1+3*w ≤ 4*w by omega)
        _ ≤ 70*(4*w^2) := Nat.mul_le_mul_left 70 (Nat.mul_le_mul_left 4 w2)
        _ = 280*w^2 := by ring
    calc
      _ ≤ _ := compile_length P inputWidth fuel
      _ ≤ 2*((70*c)*w^2+(70*(c*b))*w^2)+280*w^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add initial steps)) readout
      _ = (2*(70*c+70*(c*b))+280)*w^2 := by ring

/-- Serialize the actual emitted gates using the project's physical gate format. -/
def block (P : Program) (inputWidth fuel : ℕ) : V19GateStream.Block :=
  ⟨qubits P inputWidth fuel,compile P inputWidth fuel,[],[]⟩

def opcodeStream (P : Program) (inputWidth fuel : ℕ) : List Bool :=
  V19GateStream.encode (block P inputWidth fuel)

theorem opcodeStream_decodes (P : Program) (inputWidth fuel : ℕ) :
    V19GateStream.decode (opcodeStream P inputWidth fuel) = some (block P inputWidth fuel) :=
  V19GateStream.decode_encode _

end OwfCommit.V19ReversibleTransducer
