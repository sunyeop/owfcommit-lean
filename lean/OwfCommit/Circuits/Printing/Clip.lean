import OwfCommit.Circuits.Adaptive.SenderFamily
import OwfCommit.Circuits.Simulation.Meter

/-!
# A common prefix bound for a sender and its observer

The same prefix works for the load and the read on every word. Appending
an arbitrary measurement after clipping the query also preserves the
observer output, including when the observer is disabled.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open CircuitModel (machine Network Interface)
open AdaptiveSender (limit)
open SharedOpeningProgram (Hardware)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

structure Covers (M : Hardware) (c k : ℕ) : Prop where
  load : ∀ n d (w : Message), (machine M).load n d (w.take (limit c k n)) =
    (machine M).load n d w
  read : ∀ n (w : Message), (machine M).read n (w.take (limit c k n)) =
    (machine M).read n w

theorem covers (M : Hardware) : ∃ c k, Covers M c k := by
  let B := Network.ofHardware M
  obtain ⟨c,k,bound⟩ := (Network.limit_poly B.gates).add (Network.limit_poly B.reader)
  have fits (n : ℕ) : B.gates.limit n + B.reader.limit n ≤ limit c k n :=
    (bound n).trans (Nat.le_add_right _ 2)
  refine ⟨c,k,?_,?_⟩
  · intro n d w
    rw [← Network.hardware_eq M]
    have le : B.gates.limit n ≤ limit c k n := (Nat.le_add_right ..).trans (fits n)
    have out : B.output n (w.take (limit c k n)) = B.output n w := by
      unfold Network.output
      rw [B.gates.run_agree n (w := w.take (limit c k n)) (v := w)
        (by rw [List.take_take,min_eq_left le])]
    exact congrArg (CircuitModel.call (B.gates.limit n) d) out
  · intro n w
    rw [← Network.hardware_eq M]
    have le : B.reader.limit n ≤ limit c k n := (Nat.le_add_left ..).trans (fits n)
    change B.denote.read n (w.take (limit c k n)) = B.denote.read n w
    rw [← B.read_take n (w.take (limit c k n)), List.take_take, min_eq_left le, B.read_take]

variable {M : Hardware} {c k : ℕ}

theorem Covers.select (H : Covers M c k) (n d : ℕ) (w : Message) :
    (machine M).select n d (w.take (limit c k n)) = (machine M).select n d w := by
  unfold Interface.select
  rw [H.load]

theorem Covers.result (H : Covers M c k) (n : ℕ) (flag : Bool) (w z : Message) :
    (machine M).result n flag (w.take (limit c k n) ++ z) =
      (machine M).result n flag (w ++ z) := by
  by_cases h : w.length ≤ limit c k n
  · rw [List.take_of_length_le h]
  have l : limit c k n ≤ w.length := (Nat.lt_of_not_le h).le
  have t : limit c k n ≤ (w.take (limit c k n)).length := by
    rw [List.length_take, min_eq_left l]
  unfold Interface.result
  rw [← H.read n (_ ++ z), ← H.read n (w ++ z), List.take_append_of_le_length t,
    List.take_append_of_le_length l, List.take_take, min_self]

end OwfCommit.PrintedCircuit.Static.Window
