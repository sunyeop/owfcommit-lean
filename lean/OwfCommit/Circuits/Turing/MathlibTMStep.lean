import OwfCommit.Circuits.Turing.MathlibTMJobs

/-!
# The stack bank, program counter and growing output

The representation retains the stacks in numerical order, followed by
all bits emitted so far. It also accounts for every empty stack.
-/
namespace OwfCommit.UniformTuringMachine.Back

open UniformWordMachine (Program Config)
open CircuitTMReverse (Word)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2300

theorem divide {N : ℕ} (v : Vector Word N) (i : Fin N) :
    ∃ u t : List Word, u.length = i.val ∧ v.toList = u ++ v[i.val]::t ∧
      ∀ w, (v.set i.val w i.isLt).toList = u ++ w::t := by
  have lt : i.val < v.toList.length := by simp
  refine ⟨v.toList.take i.val,v.toList.drop (i.val+1),?_,?_,?_⟩
  · rw [List.length_take,min_eq_left lt.le]
  · have split := List.set_eq_take_cons_drop v.toList[i.val] lt
    rw [List.set_getElem_self,Vector.getElem_toList] at split
    exact split
  · intro w
    rw [Vector.toList_set,List.set_eq_take_cons_drop _ lt]

def image {P : Program} (c : Config P) (out : Word) : Row :=
  store c.cells.toList ++ bits out

variable (P : Program)

theorem single (c z : Config P) (e : Option Bool) (out : Word)
    (step : P.step c = .advance z e) :
    Change P c.label (image c out) z.label (image z (out ++ e.toList)) := by
  obtain ⟨q,v⟩ := c
  simp only [Program.step] at step
  cases cmd : P.table[q.val]'q.isLt <;> rw [cmd] at step
  case halt => contradiction
  case jump r =>
    cases step
    simp only [Option.toList_none,List.append_nil]
    exact jump P q r _ (by rw [dispatch,cmd])
  case push i b r =>
    cases step
    obtain ⟨u,t,len,cells,set⟩ := divide v i
    have run := push P q r i.castSucc b u (bits v[i.val] ++ none::(store t ++ bits out))
      (by rw [dispatch,cmd]) len
    simp only [image,Option.toList_none,List.append_nil,set,cells,store_append,store,
      bits_cons,List.append_assoc,List.cons_append]
    exact run
  case pop i a x y =>
    obtain ⟨u,t,len,cells,set⟩ := divide v i
    dsimp only at step
    cases read : v[i.val] with
    | nil =>
      rw [read] at step
      cases step
      have run := empty P q a x y i.castSucc u (store t ++ bits out)
        (by rw [dispatch,cmd]) len
      simp only [image,Option.toList_none,List.append_nil,cells,read,store_append,store,
        bits_nil,List.nil_append,List.append_assoc,List.cons_append]
      exact run
    | cons b w =>
      rw [read] at step
      cases step
      have run := pop P q a x y i.castSucc b u (bits w ++ none::(store t ++ bits out))
        (by rw [dispatch,cmd]) len
      simp only [image,Option.toList_none,List.append_nil,set,cells,read,store_append,store,
        bits_cons,List.append_assoc,List.cons_append]
      exact run
  case emit b r =>
    cases step
    exact emit P q r b v.toList out (by rw [dispatch,cmd]) (by rw [Vector.length_toList]; rfl)

theorem halt (c : Config P) (out : Word) (stop : P.step c = .halt) :
    Trace (machine P) (.main c.label) [] (image c out) (.seek 0 (last P) .finish)
      (store c.cells.toList).reverse (bits out) ((store c.cells.toList).length+1) := by
  apply target
  · unfold Program.step at stop
    cases cmd : P.table[c.label.val]'c.label.isLt <;> rw [cmd] at stop <;> try contradiction
    · rw [dispatch,cmd]
    · rename_i i _ _ _
      dsimp only at stop
      cases read : c.cells[i.val] <;> rw [read] at stop <;> contradiction
  · rw [Vector.length_toList]
    rfl

end OwfCommit.UniformTuringMachine.Back
