import OwfCommit.Circuits.RowSynthesis.Mark
import OwfCommit.Circuits.RowSynthesis.Projection

/-! Boolean signs for the projection reflection and the twisted row. -/
namespace OwfCommit.PhaseProbePredicate
open RowSynthesisCoin CHVIdealStrategy

def reject (c : Coin) {w : ℕ} (y : Bits (w+1)) (h : Bits w) (t : c.Ticket)
    (reply : Bool) : Bool :=
  match t.1 with
  | none => true
  | some b => xor (xor (want y h) b) reply

def twist {w : ℕ} (y : Bits (w+1)) (h : Bits w) (reply : Bool) : Bool :=
  xor (want y h) reply

theorem reject_rank (c : Coin) {w : ℕ} (y : Bits (w+1)) (h : Bits w)
    (t : c.Ticket) (reply : Bool) :
    reject c y h t reply =
      if (c.rank t).val < c.total then
        xor (twist y h reply) (decide ((c.rank t).val < c.flips)) else true := by
  have lim := c.twice
  rcases t with ⟨_ | (_ | _),i⟩
  · simp only [reject,Coin.rank]
    erw [ite_eq_right (show ¬ c.total + i.val < c.total by omega)]
  · have hi : i.val < c.total - c.flips := i.isLt
    simp only [reject,Coin.rank]
    erw [ite_eq_left (show c.flips + i.val < c.total by omega),
      decide_eq_false (show ¬ c.flips + i.val < c.flips by omega)]
    simp [twist]
  · have hi : i.val < c.flips := i.isLt
    simp only [reject,Coin.rank]
    erw [ite_eq_left (show i.val < c.total by omega),decide_eq_true hi]
    unfold twist
    cases want y h <;> cases reply <;> rfl

end OwfCommit.PhaseProbePredicate
