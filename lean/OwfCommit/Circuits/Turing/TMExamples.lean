import OwfCommit.Circuits.Turing.TM

/-! Concrete finite generator tables. These examples exercise a fixed
description, streaming input, moves beyond the initial input, explicit
blank writes and the distinction between timeout and empty output. -/
namespace OwfCommit.CircuitTM.Examples

open UniformWordMachine
set_option backward.isDefEq.respectTransparency false

/-- A generator for any fixed gate description. -/
def literal (v : List Bool) : Generator where
  states := v.length
  table q s :=
    if h : q.val < v.length then
      some ⟨⟨q.val+1,Nat.succ_lt_succ h⟩,s,.stay,some v[q.val]⟩
    else none
  coefficient := v.length+1
  degree := 0

private theorem literal_part (v : List Bool) (k : ℕ) (q : Fin (v.length+1)) (t : Tape)
    (remaining : q.val + k = v.length) :
    (literal v).eval (k+1) q t = some (v.drop q.val) := by
  induction k generalizing q t with
  | zero =>
    erw [Generator.eval]
    simp [literal,show q.val = v.length by omega]
  | succ k ih =>
    have h : q.val < v.length := by omega
    let j : Fin (v.length+1) := ⟨q.val+1,Nat.succ_lt_succ h⟩
    have head : (literal v).table q t.read = some ⟨j,t.read,.stay,some v[q.val]⟩ := dite_eq_left h
    erw [Generator.eval,head,List.drop_eq_getElem_cons h]
    dsimp only
    erw [ih j _ (by dsimp [j]; omega)]
    rfl

theorem literal_run (v w : List Bool) (n : ℕ) : (literal v).run n w = some v := by
  have clock : (literal v).fuel n = v.length+1 := by simp [Generator.fuel,literal]
  rw [Generator.run,clock]
  exact literal_part v v.length 0 (Tape.load w) (by simp)

/-- Read successive input bits until the first blank and emit them
unchanged. The final blank needs one more clock tick. -/
def copy : Generator where
  states := 0
  table _ x := x.map fun b => ⟨0,none,.right,some b⟩
  coefficient := 1
  degree := 1

private theorem copy_eval (w : List Bool) (n : ℕ) (left : List Symbol) :
    copy.eval (n+1) 0 ⟨left,w.map some⟩ = if w.length ≤ n then some w else none := by
  induction w generalizing n left with
  | nil => rfl
  | cons b w ih =>
    cases n with
    | zero =>
      rw [ite_eq_right (by simp)]
      rfl
    | succ n =>
      change (copy.eval (n+1) 0 ⟨none::left,w.map some⟩).map (b :: ·) = _
      rw [ih]
      by_cases fits : w.length ≤ n <;> simp [fits]

theorem copy_run (w : List Bool) (n : ℕ) :
    (copy.compile.run n w).map Result.output = if w.length ≤ n then some w else none := by
  rw [Generator.correct,Generator.run,show copy.fuel n = n+1 by simp [copy,Generator.fuel]]
  exact copy_eval w n []

/-- Erase the first input bit and complement the second.
Move left of the input, read blank, return through the overwritten positions,
read the complement and finally check the blank just written under the head.
-/
def revisit : Generator where
  states := 6
  table q s :=
    match q.val,s with
    | 0,some x => some ⟨1,none,.right,some x⟩
    | 1,some y => some ⟨2,some (!y),.left,some y⟩
    | 2,none => some ⟨3,some true,.left,none⟩
    | 3,none => some ⟨4,some false,.right,some false⟩
    | 4,some true => some ⟨5,none,.right,some true⟩
    | 5,some z => some ⟨6,none,.stay,some z⟩
    | 6,none => none
    | _,_ => some ⟨q,s,.stay,none⟩
  coefficient := 1
  degree := 1

theorem revisit_run (x y : Bool) (w : List Bool) :
    (revisit.compile.run 6 (x::y::w)).map Result.output = some [x,y,false,true,!y] := by
  rw [Generator.correct]
  rfl

theorem revisit_reader (x y : Bool) (w : List Bool) :
    (revisit.reader.program.run ((revisit.reader.coefficient+1)*(6+1)^revisit.reader.degree - 1)
      (x::y::w)).map Result.output = some [x,y,false,true,!y] := by
  rw [Generator.reader_correct]
  rfl

theorem revisit_timeout (x y : Bool) (w : List Bool) :
    (revisit.compile.run 5 (x::y::w)).map Result.output = none := by
  rw [Generator.correct]
  rfl

theorem zero_clock (n : ℕ) (w : List Bool) :
    let G := { copy with coefficient := 0 }
    (G.reader.program.run ((G.reader.coefficient+1)*(n+1)^G.reader.degree - 1)
      w).map Result.output = none ∧
    ((literal []).compile.run n w).map Result.output = some [] := by
  intro G
  rw [Generator.reader_correct,Generator.correct,literal_run,Generator.run,
    show G.fuel n = 0 by simp [G,Generator.fuel]]
  exact ⟨rfl,rfl⟩

end OwfCommit.CircuitTM.Examples
