import OwfCommit.Circuits.Turing.MathlibTMControl

/-!
# Scanning the stack delimiters and the output

One blank terminates each stack, including an empty one. A scan passes
exactly the requested number of stacks. The output is an ordinary
sequence of nonblank symbols to the right of the last delimiter.
-/
namespace OwfCommit.UniformTuringMachine.Back

open UniformWordMachine (Program)
open CircuitTMReverse (Symbol Word)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2300

def store : List Word → Row
  | [] => []
  | w::ws => bits w ++ none :: store ws

theorem store_append (u v : List Word) : store (u ++ v) = store u ++ store v := by
  induction u with
  | nil => rfl
  | cons w u ih => simp [store,ih]

@[simp] theorem bits_count (w : Word) : (bits w).count none = 0 := by
  induction w <;> simp_all

@[simp] theorem store_count (ws : List Word) : (store ws).count none = ws.length := by
  induction ws <;> simp_all [store]

variable (P : Program)

theorem seek_word (m n : Count P) (job : Job P) (w : Word) (L R : Row) (h : m.val ≠ 0) :
    Trace (machine P) (.seek m n job) L (bits w ++ none::R)
      (.seek (down m) n job) ((bits w ++ [none]).reverse ++ L) R (w.length+1) := by
  induction w generalizing L with
  | nil =>
    refine Trace.right (q := .seek (down m) n job) ?_ .refl
    simp [machine,code,h]
  | cons b w ih =>
    rw [bits_cons,List.cons_append,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    refine Trace.right ?_ (ih (some b::L))
    simp [machine,code,h]

theorem seek (m n : Count P) (job : Job P) (ws : List Word) (L R : Row)
    (h : ws.length = m.val) :
    Trace (machine P) (.seek m n job) L (store ws ++ R)
      (.seek 0 n job) ((store ws).reverse ++ L) R (store ws).length := by
  induction ws generalizing m L with
  | nil =>
    obtain rfl : m = 0 := Fin.ext h.symm
    exact .refl
  | cons w ws ih =>
    have hm : m.val ≠ 0 := by rw [← h]; simp
    have short : ws.length = (down m).val := by simp [down,← h]
    have ht := (seek_word P m n job w L (store ws ++ R) hm).trans
      (ih (down m) ((bits w ++ [none]).reverse ++ L) short)
    have eq : (store (w::ws)).length = w.length+1 + (store ws).length := by
      simp only [store,List.length_append,bits_length,List.length_cons]
      omega
    rw [eq]
    simpa only [store,List.append_assoc,List.cons_append,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] using ht

theorem append (q : Label P) (b : Bool) (out : Word) (L : Row) :
    Trace (machine P) (.append b q) L (bits out) (.back (last P) q)
      ((bits out).reverse ++ L) [some b] (out.length+1) := by
  induction out generalizing L with
  | nil =>
    exact Trace.extend (q := .back (last P) q) (a := some b) rfl .refl
  | cons a out ih =>
    rw [bits_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact Trace.right rfl (ih (some a::L))

end OwfCommit.UniformTuringMachine.Back
