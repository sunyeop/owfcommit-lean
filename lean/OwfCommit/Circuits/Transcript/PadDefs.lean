import OwfCommit.Circuits.Control.DeferUniform
import OwfCommit.Circuits.Simulation.OracleBase

/-!
# Appending a private record register to a feed-forward call

The original commands address the same data qubits and the same
classical history slots. A final unconditional word can write a
classical mask into the new suffix, with at most one X per bit.
-/
namespace OwfCommit.TranscriptCircuit

open CircuitDefer (Program Op Valid describe cost)
open CHVStartupWirePadding (padWord padStep_raw padWord_length)
open SimulatorCoinsInitWord (write write_length)
open GateStream (rawStep)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

variable {q s : ℕ}

def padOp (b : ℕ) : Op q s → Op (q+b) s
  | .gates g w => .gates g (padWord b w)
  | .save j (.measure i) => .save j (.measure (Fin.castAdd b i))
  | .save j (.nand u v hu hv) => .save j (.nand u v hu hv)

def pad (b : ℕ) (A : Program q s) : Program (q+b) s := A.map (padOp b)

def log (b : ℕ) (A : Program q s) (mask : Bits b) : Program (q+b) s :=
  pad b A ++ [.gates none (write (q+b) q (List.ofFn mask))]

variable (b : ℕ) (A : Program q s) (mask : Bits b)

theorem destination_pad (a : Op q s) : (padOp b a).destination = a.destination := by
  cases a with
  | gates g w => rfl
  | save j src => cases src <;> rfl

theorem pad_valid (ok : Valid A) : Valid (pad b A) := by
  simpa only [Valid,pad,List.filterMap_map,Function.comp_def,destination_pad] using ok

theorem log_valid (ok : Valid A) : Valid (log b A mask) := by
  simpa only [Valid,log,List.filterMap_append,List.filterMap_cons,Op.destination,
    List.filterMap_nil,List.append_nil] using pad_valid b A ok

theorem describe_padOp (a : Op q s) : describe (padOp b a) = describe a := by
  cases a with
  | gates g w =>
    cases g <;> simp only [padOp,describe,padWord,List.map_map,Function.comp_def,padStep_raw]
  | save j src => cases src <;> rfl

theorem describe_pad : (pad b A).map describe = A.map describe := by
  simp only [pad,List.map_map,Function.comp_def,describe_padOp]

theorem describe_log : (log b A mask).map describe =
    A.map describe ++ [⟨true,false,0,0,0,(write (q+b) q (List.ofFn mask)).map rawStep⟩] := by
  rw [log,List.map_append,describe_pad]
  rfl

theorem pad_length : (pad b A).length = A.length := List.length_map _

theorem log_length : (log b A mask).length = A.length + 1 := by
  rw [log,List.length_append,pad_length]
  rfl

theorem cost_padOp (a : Op q s) : (padOp b a).cost = a.cost := by
  cases a with
  | gates g w => exact padWord_length _ _
  | save j src => cases src <;> rfl

theorem cost_pad : cost (pad b A) = cost A := by
  simp only [cost,pad,List.map_map,Function.comp_def,cost_padOp]

theorem cost_log : cost (log b A mask) ≤ cost A + b := by
  have l : (write (q+b) q (List.ofFn mask)).length ≤ b :=
    (write_length _).trans_eq List.length_ofFn
  rw [log,cost,List.map_append,List.sum_append]
  exact Nat.add_le_add (cost_pad b A).le (by simpa [Op.cost] using l)

end OwfCommit.TranscriptCircuit
