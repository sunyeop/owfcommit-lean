import OwfCommit.Circuits.Arithmetic.Emit
import OwfCommit.Binding.FiniteFlagPhase
import OwfCommit.Circuits.RowSynthesis.Moments

/-! A uniform Boolean computation gives a clean sign on each framed
input column. Two applications of the finite phase gadget give a real
sign and restore the output bit and the reversible history. -/
namespace OwfCommit.PhaseProbePhase
open ClassicalInteraction Matrix SimulatorCost FiniteGateSet FiniteFlagPhase
open StackProgramCompose StackProgramCode StackProgramUnary UniformWordMachine
open GateArithmeticXor RowSynthesisMoments WordAlgorithmGrowth
open private OwfCommit.ReversibleTransducerSchedule.outputWire
  OwfCommit.ReversibleTransducerSchedule.start_output from OwfCommit.Machines.ReversibleTransducerSchedule
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable (M : Machine) (m : ℕ)
abbrev q := qubits M.program m (M.fuel m) 1
abbrev evaluator := compile M.program m (M.fuel m) 1
def answer : Fin (q M m) :=
  OwfCommit.ReversibleTransducerSchedule.outputWire (2*m)
    (ReversibleTransducerStep.width M.program (m+M.fuel m)) 1 (M.fuel m) 0
def stage := computePhase (evaluator M m) (answer M m)
def circuit : WireWord (q M m) := stage M m ++ stage M m
def frame (u : Word) (b : Bool) : Bits (q M m) :=
  registers M.program m (M.fuel m) 1 u (fun _ => b)
def port (u : Word) := basis (q M m) (frame M m u false)

theorem answer_val : (answer M m).val =
    2*m + (M.fuel m+1)*ReversibleTransducerStep.width M.program (m+M.fuel m) := rfl

theorem frame_answer (u : Word) (b : Bool) : frame M m u b (answer M m) = b :=
  OwfCommit.ReversibleTransducerSchedule.start_output _ (fun _ => b) _

theorem eval_one {u : Word} {b : Bool} (ok : Outputs M m u [b]) :
    ReversibleOWFReadout.evalResult 1 (M.program.run (M.fuel m) u) = fun _ => b := by
  obtain ⟨a,h,e⟩ := ok
  change M.program.run (M.fuel m) u = some a at h
  rcases a with ⟨out,steps⟩
  change out = [b] at e
  subst out
  rw [h,ReversibleOWFReadout.evalResult]
  funext j
  fin_cases j
  rfl

theorem evaluate {u : Word} {b : Bool} (fits : u.length ≤ m) (ok : Outputs M m u [b])
    (i : Fin (2^q M m)) :
    run (evaluator M m) i (port M m u) = if i = basis _ (frame M m u b) then 1 else 0 := by
  obtain ⟨a,rfl⟩ := (basis (q M m)).surjective i
  rw [port,evaluator,frame,GateArithmeticXor.run_entry _ _ _ _ _ fits,eval_one M m ok]
  simp only [Bool.false_xor,frame,(basis _).injective.eq_iff]

def inputColumn (u : Word) : RewindCircuit.Rect 1 (2^q M m) :=
  fun i _ => if i = port M m u then 1 else 0

theorem input_entry (u : Word) (B : Operator (2^q M m)) (i : Fin (2^q M m)) (j : Fin 1) :
    (B * inputColumn M m u) i j = B i (port M m u) := by
  simp [Matrix.mul_apply,inputColumn]

theorem carry {u : Word} {b : Bool} (fits : u.length ≤ m) (ok : Outputs M m u [b]) :
    Carries (run (evaluator M m) * inputColumn M m u)
      (fun i => (basis (q M m)).symm i (answer M m)) (fun _ => b) := by
  intro i j hit
  rw [input_entry,evaluate M m fits ok] at hit
  by_cases e : i = basis _ (frame M m u b)
  · subst i
    simp only [Equiv.symm_apply_apply,frame_answer]
  · exact (hit (ite_eq_right e)).elim

theorem entry {u : Word} {b : Bool} (fits : u.length ≤ m) (ok : Outputs M m u [b])
    (i : Fin (2^q M m)) :
    run (circuit M m) i (port M m u) = if i = port M m u then (phase b : ℂ) else 0 := by
  have H := computePhase_intertwines _ _ _ _ (carry M m fits ok)
  rw [← input_entry M m u (run (circuit M m)) i 0,circuit,stage,run_append,Matrix.mul_assoc,H,
    ← Matrix.mul_assoc,H,Matrix.mul_assoc,logicalPhase_diagonal,Matrix.diagonal_mul_diagonal,
    Matrix.mul_diagonal]
  cases b <;> by_cases e : i = port M m u <;>
    simp [inputColumn,phaseValue,phase,e]

theorem resources :
    Poly id (q M) ∧ Poly id (fun n => (circuit M n).length) := by
  obtain ⟨Q,L⟩ := GateArithmeticXor.resources M.program (self id) ((self id).fuel M) (const id 1)
  have H := ((const id 2).mul L).add (const id 2)
  exact ⟨Q,(H.add H).mono (fun n => by simp [circuit,stage,evaluator])⟩

end
end OwfCommit.PhaseProbePhase
