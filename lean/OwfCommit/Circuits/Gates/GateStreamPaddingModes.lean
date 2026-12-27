import OwfCommit.Extraction.CHV.StartupWirePadding

/-! Pad a validated gate block with spectator wires. Both stream modes use
the same extension, including the adjoint portion of rewind execution. -/
namespace OwfCommit.GateStreamPaddingModes

open SimulatorCost GateStream UniformInverter CHVStartupWirePadding

/-- Use the original addressed gates on the leading wires of a wider block. -/
def padBlock (b : Block) (s : ℕ) : Block :=
  ⟨b.qubits+s, padWord s b.forward, padWord s b.matchPhase, padWord s b.zeroPhase⟩

@[simp] theorem padBlock_qubits (b : Block) (s : ℕ) : (padBlock b s).qubits = b.qubits+s := rfl

private theorem padWord_append {q : ℕ} (s : ℕ) (a b : List (PhysicalStep q)) :
    padWord s (a ++ b) = padWord s a ++ padWord s b := List.map_append

theorem padWord_backward {q : ℕ} (s : ℕ) (word : List (PhysicalStep q)) :
    padWord s (backward word) = backward (padWord s word) := by
  simp only [padWord, backward, List.map_reverse, List.map_map, Function.comp_def]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro g _
  cases g
  rfl

/-- Commute suffix padding with both literal word-generation modes. -/
theorem blockWord_pad (mode : Mode) (b : Block) (s : ℕ) :
    blockWord mode (padBlock b s) = padWord s (blockWord mode b) := by
  cases mode with
  | chronological =>
    change padWord s b.forward ++ (padWord s b.matchPhase ++ padWord s b.zeroPhase) =
      padWord s (b.forward ++ (b.matchPhase ++ b.zeroPhase))
    rw [padWord_append, padWord_append]
  | rewind => simp only [blockWord_rewind, padBlock, padWord_append, padWord_backward]

theorem run_blockWord_pad (mode : Mode) (b : Block) (s : ℕ) :
    run (blockWord mode (padBlock b s)) = extendMatrix (run (blockWord mode b)) := by
  rw [blockWord_pad]
  exact run_pad s (blockWord mode b)

/-- Every data entry is preserved on the same spectator coordinate, and
different spectator coordinates have zero cross entries. -/
theorem blockWord_pad_entry (mode : Mode) (b : Block) (s : ℕ)
    (i j : Fin (2^b.qubits)) (u v : Fin (2^s)) :
    run (blockWord mode (padBlock b s)) (pairBasis b.qubits s (i,u)) (pairBasis b.qubits s (j,v)) =
      if u = v then run (blockWord mode b) i j else 0 := by
  rw [blockWord_pad]
  exact run_pad_entry s (blockWord mode b) i j u v

end OwfCommit.GateStreamPaddingModes
