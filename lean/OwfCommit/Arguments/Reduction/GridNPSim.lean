import OwfCommit.Arguments.Reduction.GridNPBase

/-! The control register and the last emitted bit are replicated in all
columns. A push shifts just one stack away from column zero, and a pop
shifts it towards column zero. Halting fixes every column. -/
namespace OwfCommit.GridNP

open UniformWordMachine

private abbrev Stack (P : Program) := Fin (P.extraStacks + 1)
private abbrev Symbol (P : Program) :=
  Fin (P.extraLabels + 1) × Bool × (Stack P → Option Bool)

private def grid (P : Program) : System (Symbol P) where
  init x := (0, false, fun i => if i = 0 then x else none)
  answer x := x.2.1
  update atTop top left here right :=
    match P.table[top.1.val]'top.1.isLt with
    | .halt => here
    | .jump next => (next,here.2.1,here.2.2)
    | .emit bit next => (next,bit,here.2.2)
    | .push stack bit next =>
      (next,here.2.1,fun i => if stack = i then
        (if atTop then some bit else left.2.2 stack) else here.2.2 i)
    | .pop stack empty zero one =>
      match top.2.2 stack with
      | none => (empty,here.2.1,here.2.2)
      | some bit => (if bit then one else zero,here.2.1,
          fun i => if stack = i then right.2.2 stack else here.2.2 i)

private def tick (P : Program) (q : Config P × Bool) : Config P × Bool :=
  match P.step q.1 with
  | .halt => q
  | .advance cfg emitted => (cfg,emitted.getD q.2)

private def column (P : Program) (cells : Vector (List Bool) (P.extraStacks+1))
    (j : ℕ) (i : Stack P) : Option Bool := (cells[i.val]'i.isLt)[j]?

private def view (P : Program) (q : Config P × Bool) (j : ℕ) : Symbol P :=
  (q.1.label, q.2, column P q.1.cells j)

private theorem column_set (P : Program) (cells : Vector (List Bool) (P.extraStacks+1))
    (stack : Stack P) (word : List Bool) (j : ℕ) :
    column P (cells.set stack.val word stack.isLt) j =
      fun i => if stack = i then word[j]? else column P cells j i := by
  funext i
  simp only [column,Vector.getElem_set,Fin.val_inj]
  split <;> rfl

private theorem inserted (word : List Bool) (bit : Bool) (j : ℕ) :
    (bit :: word)[j]? = if j == 0 then some bit else word[j-1]? := by
  cases j <;> rfl

private theorem update_view (P : Program) (q : Config P × Bool) (j : ℕ) :
    (grid P).update (j == 0) (view P q 0) (view P q (j-1)) (view P q j)
      (view P q (j+1)) = view P (tick P q) j := by
  rcases q with ⟨cfg,b⟩
  simp only [grid,tick,Program.step,view]
  cases inst : P.table[cfg.label.val]'cfg.label.isLt with
  | halt | jump | emit => rfl
  | push stack bit next =>
    simp only [column_set,inserted]
    rfl
  | pop stack empty zero one =>
    have head : column P cfg.cells 0 stack =
        (cfg.cells[stack.val]'stack.isLt)[0]? := rfl
    simp only [head]
    cases top : cfg.cells[stack.val]'stack.isLt with
    | nil => rfl
    | cons bit rest =>
      have shifted : column P cfg.cells (j+1) stack = rest[j]? := by
        rw [column,top,List.getElem?_cons_succ]
      simp only [List.getElem?_cons_zero,shifted,column_set]
      rfl

private theorem view_start (P : Program) (input : Message) (j : ℕ) :
    (grid P).init input[j]? = view P (P.start input,false) j := by
  simp only [grid,view,Program.start,Prod.mk.injEq,true_and]
  funext i
  simp only [column,Vector.getElem_ofFn]
  split
  · rfl
  · exact List.getElem?_nil.symm

private theorem evolve_view (P : Program) (input : Message) (t j : ℕ) :
    evolve (grid P) input t j = view P ((tick P)^[t] (P.start input,false)) j := by
  induction t generalizing j with
  | zero => exact view_start P input j
  | succ t ih =>
    rw [evolve,Function.iterate_succ_apply']
    simp only [ih]
    exact update_view P _ j

/-- Folding over the emitted bits retains the latest bit, or the original
register value when no instruction emits anything. -/
private theorem eval_answer (P : Program) (t : ℕ) (cfg : Config P) (b : Bool) (out : Result)
    (done : P.eval t cfg = some out) :
    ((tick P)^[t] (cfg,b)).2 = out.output.foldl (fun _ y => y) b := by
  induction t generalizing cfg b out with
  | zero => simp [Program.eval] at done
  | succ t ih =>
    rw [Program.eval] at done
    cases step : P.step cfg with
    | halt =>
      rw [step] at done
      cases done
      have fixed : tick P (cfg,b) = (cfg,b) := by simp [tick,step]
      rw [Function.iterate_fixed fixed]
      rfl
    | advance next emitted =>
      rw [step] at done
      obtain ⟨tail,run,rfl⟩ := Option.map_eq_some_iff.mp done
      have update : tick P (cfg,b) = (next,emitted.getD b) := by simp [tick,step]
      rw [Function.iterate_succ_apply,update,ih next _ tail run]
      cases emitted <;> rfl

theorem simulation (P : Program) :
    ∃ (α : Type) (_ : Fintype α) (S : System α), Simulates P S := by
  refine ⟨Symbol P,inferInstance,grid P,?_⟩
  intro t input b k run
  rw [evolve_view]
  exact eval_answer P t (P.start input) false ⟨[b],k⟩ run

end OwfCommit.GridNP
