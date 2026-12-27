import OwfCommit.Arguments.Verifiers.InputSizedVerifier
import OwfCommit.Circuits.AdaptiveControl.AdaptiveCompilerScopeInput
import OwfCommit.Machines.ReversibleTransducer

/-! The adaptive verifier's gate table and observer can each be run
coherently on a register of known width. A table reads at most one new
input bit per instruction, even when the full history is much longer. -/
namespace OwfCommit.InputSizedController

open ClassicalInteraction SimulatorCost UniformWordMachine FiniteGateSet
open ReversibleTransducer ReversibleTransducerIO
open AdaptiveVerifierQuery SharedOpening
open scoped BigOperators

variable (M : Machine) (size : ℕ)

def queryPrefix (query : Message) : Message := query.take (M.fuel size)

theorem run_prefix (query : Message) : M.run size (queryPrefix M size query) = M.run size query := by
  apply AdaptiveCompilerScope.Input.run_take
  simp [queryPrefix]

def read (query : Message) : Option Result :=
  let t := M.fuel size
  decodeResult (t+t) (ReversibleTransducerSchedule.decodedBits (network M.program t (t+t)) t
    (inputCode t (queryPrefix M size query)))

theorem read_eq (query : Message) : read M size query = M.run size query := by
  exact (decodeResult_run M.program (M.fuel size) (M.fuel size) (queryPrefix M size query)
    (List.length_take_le _ _)).trans (run_prefix M size query)

def word := compileMachine M size (M.fuel size)

/-- The same physical word works on all histories, including superpositions.
The result is added to a target while the query prefix and scratch are restored. -/
theorem coherent {I : Type*} [Fintype I] (ref : ℕ) (query : I → Message)
    (target : I → Bits (resultWidth (M.fuel size+M.fuel size))) (reference : I → Fin (2^ref))
    (amplitude : I → ℂ) (a : Bits (qubits M.program (M.fuel size) (M.fuel size))) (u : Fin (2^ref)) :
    let t := M.fuel size
    let q := qubits M.program t t
    (∑ i, run (CHVStartupWirePadding.padWord ref (word M size))
        (CHVStartupWirePadding.pairBasis q ref (basis q a,u))
        (CHVStartupWirePadding.pairBasis q ref
          (basis q (registers M.program t t (queryPrefix M size (query i)) (target i)),reference i)) * amplitude i) =
      ∑ i, if u = reference i ∧ a = registers M.program t t (queryPrefix M size (query i)) (fun j => xor (target i j)
        (resultCode (t+t) (M.run size (query i)) j)) then amplitude i else 0 := by
  have h := run_reference_superposition M.program (M.fuel size) (M.fuel size) ref
    (fun i => queryPrefix M size (query i)) (fun _ => List.length_take_le _ _) target reference amplitude a u
  have same (i : I) : M.program.run (M.fuel size) (queryPrefix M size (query i)) = M.run size (query i) :=
    run_prefix M size (query i)
  simpa only [word,compileMachine,same] using h

theorem resources (M : Machine) : ∃ c k : ℕ, ∀ s,
    qubits M.program (M.fuel s) (M.fuel s) + (word M s).length ≤ c*(s+1)^k := by
  obtain ⟨a,b,bound⟩ := quadratic_resources M.program
  refine ⟨(a+b)*(2*M.coefficient+1)^2,M.degree*2,fun s => ?_⟩
  have ⟨h₁,h₂⟩ := bound (M.fuel s) (M.fuel s)
  have scale : M.fuel s+M.fuel s+1 ≤ (2*M.coefficient+1)*(s+1)^M.degree := by
    simp only [Machine.fuel,Nat.add_mul,Nat.mul_assoc,one_mul]
    have positive : 0 < (s+1)^M.degree := by positivity
    omega
  calc
    _ ≤ (a+b)*(M.fuel s+M.fuel s+1)^2 := by simpa only [word, compileMachine, Nat.add_mul] using Nat.add_le_add h₁ h₂
    _ ≤ (a+b)*(((2*M.coefficient+1)*(s+1)^M.degree)^2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_assoc]

open private OwfCommit.SharedOpeningProgram.fromBlock from OwfCommit.Model.SharedOpeningProgram

open private OwfCommit.InputSizedVerifier.observe_value from OwfCommit.Arguments.Verifiers.InputSizedVerifier

noncomputable section
variable (A : AdaptiveVerifierProgram.Program) (q : Query)

/-- Parse the gate block written by the coherent table and apply the
same memory-width and wire checks as the actual adaptive verifier. -/
def load : Option (Word q.round.d q.round.d) := do
  let r ← read A.gates q.round.size q.encode
  let b ← (GateStream.decodeMetered r.output).1
  let p := Nat.clog 2 q.round.d
  if h : 2^p = q.round.d then
    if fits : p ≤ b.qubits then some (h ▸ OwfCommit.SharedOpeningProgram.fromBlock p b fits) else none
  else none

theorem load_native : load A q = AdaptiveVerifierProgram.load
    (InputSizedVerifier.reclock A q.round.size) q := by
  rw [InputSizedVerifier.load_eq]
  simp only [load,SharedOpeningProgram.adaptive,read_eq]

def observed {e : ℕ} (i : Fin (2^e)) : Option (Message × Message) :=
  let s := read (SenderMachine.observer A) q.round.size
    ((true::q.encode) ++ List.ofFn ((basis e).symm i))
  decodeReport ((s.map Result.output).getD [])

theorem measured_native (W : Word q.round.d q.round.d) :
    W.record (observed A q) = AdaptiveVerifierProgram.measure (InputSizedVerifier.reclock A q.round.size) q W := by
  rw [InputSizedVerifier.measure_eq]
  unfold Word.send
  congr 1
  funext i
  unfold observed report
  rw [read_eq,OwfCommit.InputSizedVerifier.observe_value]

end
end OwfCommit.InputSizedController
