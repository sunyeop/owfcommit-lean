import OwfCommit.Circuits.Interactions.ExchangeBase

/-! The logical action of two disjoint register blocks, including the
zero-length case and wires in the gap between them. -/
namespace OwfCommit.CircuitExchange

variable (p a b l : ℕ) (left : a+l ≤ b) (right : b+l ≤ p)

theorem first (x : Bits p) (j : Fin l) :
    act p a b l left right x ⟨a+j.val,by omega⟩ = x ⟨b+j.val,by omega⟩ := by
  unfold act
  rw [dite_eq_left (by dsimp; omega)]
  simp

theorem second (x : Bits p) (j : Fin l) :
    act p a b l left right x ⟨b+j.val,by omega⟩ = x ⟨a+j.val,by omega⟩ := by
  unfold act
  rw [dite_eq_right (by dsimp; omega),dite_eq_left (by dsimp; omega)]
  simp

theorem outside (x : Bits p) (j : Fin p)
    (ha : j.val < a ∨ a+l ≤ j.val) (hb : j.val < b ∨ b+l ≤ j.val) :
    act p a b l left right x j = x j := by
  unfold act
  rw [dite_eq_right (by omega),dite_eq_right (by omega)]

theorem classify (i : Fin p) :
    (∃ j, i = lo p a b l left right j) ∨
    (∃ j, i = hi p a b l left right j) ∨
    ((i.val < a ∨ a+l ≤ i.val) ∧ (i.val < b ∨ b+l ≤ i.val)) := by
  by_cases fst : a ≤ i.val ∧ i.val < a+l
  · left
    exact ⟨⟨i.val-a,by omega⟩,Fin.ext (show i.val = a + (i.val-a) by omega)⟩
  right
  by_cases snd : b ≤ i.val ∧ i.val < b+l
  · left
    exact ⟨⟨i.val-b,by omega⟩,Fin.ext (show i.val = b + (i.val-b) by omega)⟩
  exact .inr (by omega)

theorem involutive : Function.Involutive (act p a b l left right) := by
  intro x
  funext i
  rcases classify p a b l left right i with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨ha,hb⟩
  · exact (first p a b l left right _ j).trans (second p a b l left right x j)
  · exact (second p a b l left right _ j).trans (first p a b l left right x j)
  · exact (outside p a b l left right _ i ha hb).trans (outside p a b l left right x i ha hb)

end OwfCommit.CircuitExchange
