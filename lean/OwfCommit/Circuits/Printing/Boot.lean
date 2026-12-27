import OwfCommit.Circuits.Printing.Bridge
import OwfCommit.Simulation.VerifierInput.Source

/-!
# The first physical word of an arbitrary finite program

The unary private width, the number of measured qubits and the raw gate
addresses are recovered by running the original bounded gate loader. A
failed run or malformed source packet gives the same zero-width identity
as the original semantics. This uses no promise on the generated statement.
-/
namespace OwfCommit.PrintedCircuit.Static.Boot

open SharedOpeningProgram (Hardware sourcePhysical)
open FreshAncilla (Simple)
open VerifierInputLoad (instructions cast_raw)
open VerifierInputSource (rule init create)
open CircuitModel (machine prepared)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmJoin (digits)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open CircuitDefer (Uniform)
open VerifierInputList (Commands)
open GateStream (rawStep)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 2800

variable (M : Hardware)

def data (n : ℕ) := (sourcePhysical M n).memoryBits

theorem has_word (n : ℕ) :
    ∃ A : Simple (data M n), A.rawWord = (sourcePhysical M n).word := by
  unfold data sourcePhysical
  rw [rule]
  unfold create
  cases GraphWire.readUnary (init M n) with
  | none => exact ⟨Simple.stopped 0,rfl⟩
  | some pair =>
    rcases pair with ⟨q,t⟩
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases GateStream.decode t with
    | none => exact ⟨Simple.stopped 0,rfl⟩
    | some B =>
      rw [Option.bind_some]
      by_cases fit : q ≤ B.qubits
      · rw [dite_eq_left fit]
        exact ⟨Simple.fromBlock q B fit (fun _ => []),Simple.fromBlock_word q B fit _⟩
      · rw [dite_eq_right fit]
        exact ⟨Simple.stopped 0,rfl⟩

def call (n : ℕ) : Simple (data M n) := (has_word M n).choose

theorem raw (n : ℕ) : (call M n).rawWord = (sourcePhysical M n).word :=
  (has_word M n).choose_spec

theorem gates (n : ℕ) :
    (call M n).gates.map rawStep = instructions (sourcePhysical M n).word := by
  rw [← raw M n]
  exact (cast_raw (Nat.pow_add 2 (data M n) (call M n).work) (call M n).gates).symm

def work (n : ℕ) := (call M n).work

theorem space (n : ℕ) : work M n = (sourcePhysical M n).word.env :=
  congrArg (fun x => x.env) (raw M n)

theorem width : Width (data M) := by
  have F := WordAlgorithmJoin.fit.mpr (WordAlgorithmGrowth.self (id : ℕ → ℕ))
  exact (width_iff _).mpr ((sized_iff _).mpr (VerifierInputSource.source F M (identity _ _)).1)

theorem work_size : Computes id CircuitAdaptiveSource.request (digits (work M)) := by
  rw [funext (space M)]
  exact (VerifierInputSource.source parsed_source.fits M parsed_source.clock).2.1

theorem uniform : Uniform id CircuitAdaptiveSource.request (fun n => (call M n).body) := by
  have U := VerifierInputSource.source parsed_source.fits M parsed_source.clock
  have e : Commands id CircuitAdaptiveSource.request (fun n => (call M n).gates.map rawStep) := by
    simp only [gates]
    exact U.2.2
  exact Simple.uniform parsed_source.fits U.1 (work_size M) e

end
end OwfCommit.PrintedCircuit.Static.Boot
