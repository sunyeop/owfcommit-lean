import OwfCommit.Circuits.Turing.MathlibTMTrace
import OwfCommit.Machines.UniformWordMachine

/-!
# A single-tape implementation of a finite Boolean stack program

The tape has one blank between consecutive stacks, followed by a blank
and the output. A stack operation shifts only the part strictly to the
left of its target. This leaves the output and all later stacks in place.
The number of delimiters to cross fits in the finite control.
-/
namespace OwfCommit.UniformTuringMachine.Back

open UniformWordMachine (Program)
open CircuitTMReverse (Symbol)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400

abbrev Label (P : Program) := Fin (P.extraLabels + 1)
abbrev Count (P : Program) := Fin (P.extraStacks + 1 + 1)

inductive Job (P : Program) where
  | finish
  | push (b : Bool) (q : Label P)
  | pop (empty zero one : Label P)
  | emit (b : Bool) (q : Label P)
  deriving Fintype

inductive PC (P : Program) where
  | main (q : Label P)
  | seek (remaining total : Count P) (job : Job P)
  | append (b : Bool) (q : Label P)
  | back (n : Count P) (q : Label P)
  | check (n : Count P) (q : Label P)
  | insert (n : Count P) (q : Label P) (carry : Symbol)
  | store (n : Count P) (q : Label P) (carry : Symbol)
  | erase (n : Count P) (q : Label P)
  | read (n : Count P) (q : Label P)
  | patch (n : Option (Count P)) (q : Label P) (carry : Symbol)
  | previous (n : Count P) (q : Label P)
  | home (q : Label P)
  deriving Fintype

variable (P : Program)

instance : Inhabited (PC P) := ⟨.main 0⟩

def last : Count P := Fin.last (P.extraStacks+1)

def down {n : ℕ} (i : Fin (n+1)) : Fin (n+1) := ⟨i.val-1,by omega⟩

/-- In a left scan, a blank after the last delimiter is the boundary. -/
def prev {n : ℕ} (i : Fin (n+1)) : Symbol → Option (Fin (n+1))
  | some _ => some i
  | none => if i.val = 0 then none else some (down i)

def dispatch (q : Label P) : PC P :=
  match P.table[q.val]'q.isLt with
  | .halt => .seek (last P) (last P) .finish
  | .jump z => .main z
  | .push i b z => .seek i.castSucc i.castSucc (.push b z)
  | .pop i e x y => .seek i.castSucc i.castSucc (.pop e x y)
  | .emit b z => .seek (last P) (last P) (.emit b z)

def code : PC P → Symbol → Option (PC P × TM0.Stmt Symbol)
  | .main q,a => some (dispatch P q,.write a)
  | .seek m n job,a =>
    if m.val = 0 then
      match job with
      | .finish => none
      | .push b q => some (.insert n q (some b),.write a)
      | .pop e x y => match a with
        | none => some (.back n e,.write a)
        | some b => some (.erase n (if b then y else x),.write a)
      | .emit b q => some (.append b q,.write a)
    else some (.seek (if a.isSome then m else down m) n job,.move .right)
  | .append b q,some _ => some (.append b q,.move .right)
  | .append b q,none => some (.back (last P) q,.write (some b))
  | .back n q,_ => some (.check n q,.move .left)
  | .check n q,a => match prev n a with
    | none => some (.main q,.move .right)
    | some j => some (.back j q,.write a)
  | .insert n q carry,_ => some (.store n q carry,.move .left)
  | .store n q carry,a => match prev n a with
    | none => some (.main q,.write carry)
    | some j => some (.insert j q a,.write carry)
  | .erase n q,_ => some (.read n q,.move .left)
  | .read n q,a => some (.patch (prev n a) q a,.move .right)
  | .patch none q carry,_ => some (.home q,.write carry)
  | .patch (some j) q carry,_ => some (.previous j q,.write carry)
  | .previous n q,_ => some (.erase n q,.move .left)
  | .home q,_ => some (.main q,.move .right)

def machine : TM0.Machine Symbol (PC P) := code P

theorem scan_prev {n : ℕ} (i : Fin (n+1)) (s : Symbol) (L : Row)
    (h : (s::L).count none = i.val) :
    ∃ j, prev i s = some j ∧ L.count none = j.val := by
  cases s with
  | none =>
    simp at h
    exact ⟨down i,by simp [prev,show i.val ≠ 0 by omega],by simp [down,← h]⟩
  | some b => exact ⟨i,rfl,by simpa [List.count_cons] using h⟩

theorem back (q : Label P) (n : Count P) (L R : Row) (h : L.count none = n.val) :
    Trace (machine P) (.back n q) L R (.main q) [] (L.reverse ++ R) (2*L.length+2) := by
  induction L generalizing n R with
  | nil =>
    have hz : n.val = 0 := h.symm
    refine Trace.outside (q := .check n q) rfl (Trace.home (q := .main q) ?_ .refl)
    simp [machine,code,prev,hz]
  | cons a L ih =>
    obtain ⟨j,step,count⟩ := scan_prev n a L h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(L.length+1)+2 = 2*L.length+2+1+1 by omega]
    refine Trace.left (q := .check n q) rfl (Trace.same ?_ (ih j (a::R) count))
    change code P (.check n q) a = some (.back j q,.write a)
    rw [code,step]

theorem insert (q : Label P) (n : Count P) (L R : Row) (s : Symbol)
    (h : L.count none = n.val) :
    Trace (machine P) (.insert n q s) L R (.main q) [] (L.reverse ++ s::R) (2*L.length+2) := by
  induction L generalizing n R s with
  | nil =>
    have hz : n.val = 0 := h.symm
    refine Trace.outside (q := .store n q s) rfl (Trace.write (q := .main q) (a := s) ?_ .refl)
    simp [machine,code,prev,hz]
  | cons a L ih =>
    obtain ⟨j,step,count⟩ := scan_prev n a L h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(L.length+1)+2 = 2*L.length+2+1+1 by omega]
    refine Trace.left (q := .store n q s) rfl (Trace.write ?_ (ih j (s::R) a count))
    change code P (.store n q s) a = some (.insert j q a,.write s)
    rw [code,step]

theorem erase (q : Label P) (n : Count P) (L R : Row) (s : Symbol)
    (h : L.count none = n.val) :
    Trace (machine P) (.erase n q) L (s::R) (.main q) [] (L.reverse ++ R) (4*L.length+4) := by
  induction L generalizing n R s with
  | nil =>
    have hz : n.val = 0 := h.symm
    have home : Trace (machine P) (.home q) [] (none::R) (.main q) [] R 1 :=
      Trace.home (q := PC.main (P := P) q) rfl .refl
    refine Trace.outside (q := .read n q) rfl
      (Trace.right (q := .patch none q none) ?_
        (Trace.write (q := .home q) (a := none) rfl ?_))
    · simp [machine,code,prev,hz]
    · simp only [Trace,atHead,Tape.mk₂,single_blank]
      exact home
  | cons a L ih =>
    obtain ⟨j,step,count⟩ := scan_prev n a L h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(L.length+1)+4 = 4*L.length+4+1+1+1+1 by omega]
    refine Trace.left (q := .read n q) rfl
      (Trace.right (q := .patch (some j) q a) ?_
        (Trace.write (q := .previous j q) (a := a) rfl (Trace.left rfl (ih j (a::R) a count))))
    change code P (.read n q) a = some (.patch (some j) q a,.move .right)
    rw [code,step]

end OwfCommit.UniformTuringMachine.Back
