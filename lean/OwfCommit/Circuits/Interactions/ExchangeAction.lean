import OwfCommit.Circuits.Interactions.ExchangeBits
import OwfCommit.Circuits.Interactions.ExchangeBatch

/-! Exact columns of the physical word. The suffix theorem permits a
following circuit to act on the permuted input without any extra phase. -/
namespace OwfCommit.CircuitExchange

open VerifierInputWalk (Steps)
open FiniteGateSet (basis)
open SimulatorCost (run)

variable (p a b l : ℕ) (left : a+l ≤ b) (right : b+l ≤ p)

theorem lo_injective : Function.Injective (lo p a b l left right) := by
  intro i j e
  exact Fin.ext (Nat.add_left_cancel (show a + i.val = a + j.val from congrArg Fin.val e))

theorem hi_injective : Function.Injective (hi p a b l left right) := by
  intro i j e
  exact Fin.ext (Nat.add_left_cancel (show b + i.val = b + j.val from congrArg Fin.val e))

theorem disjoint (j k : Fin l) :
    lo p a b l left right j ≠ hi p a b l left right k := by
  intro e
  have h : a + j.val = b + k.val := congrArg Fin.val e
  omega

theorem batch_act (x : Bits p) :
    batch (lo p a b l left right) (hi p a b l left right) (List.finRange l) x =
      act p a b l left right x := by
  have pair := batch_pair _ _ (lo_injective p a b l left right)
    (hi_injective p a b l left right) (disjoint p a b l left right)
    _ (List.nodup_finRange l) x
  funext i
  rcases classify p a b l left right i with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨ha,hb⟩
  · exact ((pair j).1.trans (ite_eq_left (List.mem_finRange j))).trans
      (first p a b l left right x j).symm
  · exact ((pair j).2.trans (ite_eq_left (List.mem_finRange j))).trans
      (second p a b l left right x j).symm
  · rw [outside p a b l left right x i ha hb]
    apply batch_outside
    · intro j eq
      have e : i.val = a+j.val := congrArg Fin.val eq
      omega
    · intro j eq
      have e : i.val = b+j.val := congrArg Fin.val eq
      omega

theorem followed (t : Steps p) (x : Bits p) (i : Fin (2^p)) :
    run (word p a b l left right ++ t) i (basis p x) =
      run t i (basis p (act p a b l left right x)) := by
  rw [word,batch_then,batch_act]

theorem action (x : Bits p) (i : Fin (2^p)) :
    run (word p a b l left right) i (basis p x) =
      if i = basis p (act p a b l left right x) then 1 else 0 := by
  simpa only [List.append_nil,run,Matrix.one_apply] using
    followed p a b l left right [] x i

end OwfCommit.CircuitExchange
