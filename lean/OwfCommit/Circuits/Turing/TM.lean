import OwfCommit.Circuits.Turing.TMStep

/-!
# Exact compilation of the single-tape circuit generator

The physical computation can recognize a halt at the third instruction
of a group of nine. For a budget of `k` tape transitions, any physical
budget from `9*k - 6` through `9*k + 2` therefore observes exactly the
same output or timeout. This interval covers both a bare generator call
and an observer call after consuming a one-step guard.
-/
namespace OwfCommit.CircuitTM

open UniformWordMachine StackProgramCode

namespace Lower

variable (G : Generator)

theorem upper (k : ℕ) (q : State G) (l r : List Symbol) (w : Word) :
    play G (9*k+2) (some (entry G q)) (memory l r w) =
      G.eval k q (tape l r w) := by
  induction k generalizing q l r w with
  | zero =>
    obtain ⟨s,u,_,read⟩ := fetch G 0 q l r w
    rw [read]
    rfl
  | succ k ih =>
    rw [Generator.eval]
    cases h : G.table q (tape l r w).read with
    | none => exact persists G (halted G q l r w h) (by omega)
    | some a =>
      obtain ⟨l',r',w',next,step⟩ := moved G (9*k+2) q l r w a h
      rw [show 9*(k+1)+2 = (9*k+2)+9 by omega,step,ih,← next]

theorem early (k : ℕ) (q : State G) (l r : List Symbol) (w : Word) {v : Word}
    (done : G.eval k q (tape l r w) = some v) :
    play G (9*k-6) (some (entry G q)) (memory l r w) = some v := by
  induction k generalizing q l r w v with
  | zero => simp [Generator.eval] at done
  | succ k ih =>
    rw [Generator.eval] at done
    cases h : G.table q (tape l r w).read with
    | none =>
      rw [h] at done
      cases done
      exact persists G (halted G q l r w h) (by omega)
    | some a =>
      rw [h] at done
      obtain ⟨tail,ok,rfl⟩ := Option.map_eq_some_iff.mp done
      have pos : k ≠ 0 := by
        intro eq
        subst k
        simp [Generator.eval] at ok
      obtain ⟨l',r',w',next,step⟩ := moved G (9*k-6) q l r w a h
      rw [next] at ok
      rw [show 9*(k+1)-6 = (9*k-6)+9 by omega,step,ih _ _ _ _ ok]
      rfl

theorem simulate (k m : ℕ) (w : Word) (lo : 9*k-6 ≤ m) (hi : m ≤ 9*k+2) :
    ((program G).run m w).map Result.output = G.eval k 0 (Tape.load w) := by
  rw [starts]
  change play G m (some (entry G 0)) (memory [] [] w) = G.eval k 0 (tape [] [] w)
  cases done : G.eval k 0 (tape [] [] w) with
  | some v => exact persists G (early G _ _ _ _ _ done) lo
  | none =>
    cases got : play G m (some (entry G 0)) (memory [] [] w) with
    | none => rfl
    | some v =>
      have late := persists G got hi
      rw [upper,done] at late
      contradiction

end Lower

namespace Generator

variable (G : Generator)

private theorem prepend_agree {k : ℕ} {r s : List Symbol} (b : Symbol)
    (same : r.take k = s.take k) : (b::r).take k = (b::s).take k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : r.take k = s.take k := by
      simpa only [List.take_take,min_eq_left (Nat.le_succ k)] using congrArg (List.take k) same
    rw [List.take_succ_cons,List.take_succ_cons,h]

private theorem agree (k : ℕ) (q : Fin (G.states+1)) (l r s : List Symbol)
    (same : r.take k = s.take k) :
    G.eval k q ⟨l,r⟩ = G.eval k q ⟨l,s⟩ := by
  induction k generalizing q l r s with
  | zero => rfl
  | succ k ih =>
    have h : (Tape.mk l r).read = (Tape.mk l s).read ∧
        r.tail.take k = s.tail.take k := by
      cases r <;> cases s <;> simp [Tape.read,List.headD] at same ⊢
      exact same
    rw [eval,eval,h.1]
    cases G.table q (Tape.mk l s).read with
    | none => rfl
    | some a =>
      apply congrArg (Option.map (a.emit.toList ++ ·))
      cases a.move with
      | left => exact ih _ _ _ _ (prepend_agree _ (prepend_agree _ h.2))
      | stay => exact ih _ _ _ _ (prepend_agree _ h.2)
      | right => exact ih _ _ _ _ h.2

/-- No query cell beyond the worst-case tape clock can influence a run. -/
theorem run_congr (n : ℕ) {u v : List Bool}
    (same : u.take (G.fuel n) = v.take (G.fuel n)) : G.run n u = G.run n v := by
  apply G.agree
  simpa only [List.map_take] using congrArg (List.map some) same

/-- A fixed input port of width `fuel n`, with an end marker for shorter
words, suffices even when the ambient query length is unbounded. -/
theorem run_take (n : ℕ) (w : List Bool) :
    G.run n (w.take (G.fuel n)) = G.run n w :=
  G.run_congr n (by rw [List.take_take,min_self])

/-- The same compiled table realizes all input words and public sizes,
including the exhausted clock and the successful empty output. -/
theorem correct (n : ℕ) (w : List Bool) :
    (G.compile.run n w).map Result.output = G.run n w := by
  rw [Machine.run,compile_fuel]
  exact Lower.simulate G (G.fuel n) _ w (by omega) (by omega)

/-- The observer consumes the first step of the increased clock before
passing its payload to this table. -/
theorem reader_correct (n : ℕ) (w : List Bool) :
    (G.reader.program.run ((G.reader.coefficient+1)*(n+1)^G.reader.degree - 1) w).map
      Result.output = G.run n w := by
  rw [reader_fuel]
  exact Lower.simulate G (G.fuel n) _ w (by omega) (by omega)

end Generator
end OwfCommit.CircuitTM
