import OwfCommit.Circuits.Turing.MathlibTMSeek

/-!
# One source instruction on the single tape

The data word grows by at most one cell and each simulated instruction
uses at most five times the current length plus six transitions.
-/
namespace OwfCommit.UniformTuringMachine.Back

open UniformWordMachine (Program)
open CircuitTMReverse (Word)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2350

variable (P : Program)

def Change (q : Label P) (u : Row) (z : Label P) (v : Row) : Prop :=
  v.length ≤ u.length + 1 ∧
    ∃ t, t ≤ 5*u.length + 6 ∧ Trace (machine P) (.main q) [] u (.main z) [] v t

theorem target (q : Label P) (n : Count P) (job : Job P) (ws : List Word) (R : Row)
    (dispatches : dispatch P q = .seek n n job) (count : ws.length = n.val) :
    Trace (machine P) (.main q) [] (store ws ++ R) (.seek 0 n job)
      (store ws).reverse R ((store ws).length+1) := by
  refine Trace.same (q := .seek n n job) ?_ ?_
  · simp [machine,code,dispatches]
  · simpa only [List.append_nil] using seek P n n job ws [] R count

theorem jump (q z : Label P) (u : Row) (d : dispatch P q = .main z) :
    Change P q u z u := by
  refine ⟨Nat.le_succ _,1,by omega,Trace.same (q := .main z) ?_ .refl⟩
  simp [machine,code,d]

theorem push (q z : Label P) (n : Count P) (b : Bool) (ws : List Word) (R : Row)
    (d : dispatch P q = .seek n n (.push b z)) (count : ws.length = n.val) :
    Change P q (store ws ++ R) z (store ws ++ some b::R) := by
  have start := target P q n _ ws R d count
  have rest := insert P z n (store ws).reverse R (some b) (by simp [count])
  rw [List.reverse_reverse,List.length_reverse] at rest
  have run := start.trans (Trace.same rfl rest)
  refine ⟨?_,_,?_,run⟩ <;> simp only [List.length_append,List.length_cons] <;> omega

theorem empty (q e x y : Label P) (n : Count P) (ws : List Word) (R : Row)
    (d : dispatch P q = .seek n n (.pop e x y)) (count : ws.length = n.val) :
    Change P q (store ws ++ none::R) e (store ws ++ none::R) := by
  have start := target P q n _ ws (none::R) d count
  have rest := back P e n (store ws).reverse (none::R) (by simp [count])
  rw [List.reverse_reverse,List.length_reverse] at rest
  have run := start.trans (Trace.same rfl rest)
  refine ⟨Nat.le_succ _,_,?_,run⟩
  rw [List.length_append]
  omega

theorem pop (q e x y : Label P) (n : Count P) (b : Bool) (ws : List Word) (R : Row)
    (d : dispatch P q = .seek n n (.pop e x y)) (count : ws.length = n.val) :
    Change P q (store ws ++ some b::R) (if b then y else x) (store ws ++ R) := by
  have start := target P q n _ ws (some b::R) d count
  have rest := erase P (if b then y else x) n (store ws).reverse R (some b) (by simp [count])
  rw [List.reverse_reverse,List.length_reverse] at rest
  have run := start.trans (Trace.same rfl rest)
  refine ⟨?_,_,?_,run⟩ <;> simp only [List.length_append,List.length_cons] <;> omega

theorem emit (q z : Label P) (b : Bool) (ws : List Word) (out : Word)
    (d : dispatch P q = .seek (last P) (last P) (.emit b z))
    (count : ws.length = (last P).val) :
    Change P q (store ws ++ bits out) z (store ws ++ bits (out ++ [b])) := by
  have start := target P q _ _ ws (bits out) d count
  have scan := append P z b out (store ws).reverse
  have rest := back P z (last P) ((bits out).reverse ++ (store ws).reverse) [some b]
    (by simp [count])
  have run := (start.trans (Trace.same rfl scan)).trans rest
  simp only [List.reverse_append,List.reverse_reverse,List.append_assoc,List.length_append,
    List.length_reverse,bits_length] at run
  rw [bits_append,bits_cons,bits_nil]
  refine ⟨?_,_,?_,run⟩ <;> simp only [List.length_append,bits_length,List.length_cons,
    List.length_nil] <;> omega

end OwfCommit.UniformTuringMachine.Back
