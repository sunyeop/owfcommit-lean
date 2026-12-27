import OwfCommit.Simulation.SimulatorCost

/-! Exact gate substitution at a fixed register width. A physical realization
supplies the replacement word and its exact action for each source opcode. -/
namespace OwfCommit.SZKForwardCost

open Matrix SimulatorCost

structure Substitution (source physical : GateSet) (w : ℕ) where
  word : source.Instruction w → List (Step physical w)
  denotes : ∀ op, run (word op) = (source.gate op).val

namespace Substitution

variable {source physical : GateSet} {w : ℕ} (D : Substitution source physical w)

def decodeStep (s : Step source w) : List (Step physical w) :=
  if s.2 then backward (D.word s.1) else D.word s.1

def decode (l : List (Step source w)) : List (Step physical w) :=
  l.flatMap D.decodeStep

@[simp] theorem run_decodeStep (s : Step source w) : run (D.decodeStep s) = step s := by
  obtain ⟨op, inverse⟩ := s
  cases inverse <;> simp [decodeStep, step, D.denotes, run_backward]

/-- Substitution preserves the actual matrix, including the phases of inverse instructions. -/
theorem run_decode (l : List (Step source w)) : run (D.decode l) = run l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    change run (D.decodeStep s ++ D.decode rest) = run rest * step s
    rw [run_append, ih, D.run_decodeStep]

@[simp] theorem length_decodeStep (s : Step source w) :
    (D.decodeStep s).length = (D.word s.1).length := by
  obtain ⟨op, inverse⟩ := s
  cases inverse <;> simp [decodeStep, backward]

theorem length_decode (l : List (Step source w)) :
    (D.decode l).length = (l.map fun s => (D.word s.1).length).sum := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    change (D.decodeStep s ++ D.decode rest).length =
      (D.word s.1).length + (rest.map fun t => (D.word t.1).length).sum
    rw [List.length_append, D.length_decodeStep, ih]

theorem length_decode_le (l : List (Step source w)) (q : ℕ)
    (each : ∀ op, (D.word op).length ≤ q) : (D.decode l).length ≤ q * l.length := by
  induction l with
  | nil => simp [decode]
  | cons s rest ih =>
    change (D.decodeStep s ++ D.decode rest).length ≤ q * (rest.length + 1)
    rw [List.length_append, D.length_decodeStep, Nat.mul_succ]
    exact (Nat.add_le_add (each s.1) ih).trans_eq (Nat.add_comm _ _)

end Substitution
end OwfCommit.SZKForwardCost
