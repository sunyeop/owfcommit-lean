import OwfCommit.Machines.TapeSimulation.Program

/-! Execution of the seven added instructions. Only the input and the
single extra stack change during this phase. -/
namespace OwfCommit.TapeSimulationFrames

open UniformWordMachine TapeSimulationProgram
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] wrap

variable (P : Program)

def frame (i : Fin 7) (u v : List Bool) : Config (wrap P) :=
  ⟨pc P i,(P.start u).cells.push v⟩

theorem start (u : List Bool) : (wrap P).start u = frame P 0 u [] := by
  have h : ((wrap P).start u).cells = (P.start u).cells.push [] := by
    apply Vector.ext
    intro i hi
    change i < P.extraStacks+1+1 at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with p | p
    · rw [Vector.getElem_push_lt p]
      simp only [Program.start,Vector.getElem_ofFn,Fin.ext_iff,Fin.val_zero]
    · subst i
      rw [Vector.getElem_push_eq]
      simp only [Program.start,Vector.getElem_ofFn,Fin.ext_iff,Fin.val_zero]
      simp
  exact congrArg (Config.mk (P := wrap P) (pc P 0)) h

theorem fresh (u : List Bool) :
    (P.start u).cells[0]'(Nat.succ_pos _) = u := by simp [Program.start]

theorem write (u v : List Bool) :
    (P.start u).cells.set 0 v (Nat.succ_pos _) = (P.start v).cells := by
  apply Vector.ext
  intro i hi
  by_cases h : i = 0
  · subst i
    simp [Program.start]
  · simp only [Program.start,Vector.getElem_set,Vector.getElem_ofFn,Fin.ext_iff,Fin.val_zero,
      ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem table_at (i : Fin 7) : table P (pc P i) = header P i := by
  rw [table,pc,Fin.addCases_left]

theorem forward (b : Bool) (u v : List Bool) :
    (wrap P).step (frame P 0 (b::u) v) =
      .advance (frame P (if b then 2 else 1) u v) none := by
  cases b <;> simp [Program.step,frame,table_at,header,Vector.set_push,fresh,write]

theorem store (b : Bool) (u v : List Bool) :
    (wrap P).step (frame P (if b then 2 else 1) u v) =
      .advance (frame P 0 u (b::v)) none := by
  cases b <;> simp [Program.step,frame,table_at,header,aux,Vector.set_push]

theorem forward_end (v : List Bool) :
    (wrap P).step (frame P 0 [] v) = .advance (frame P 3 [] v) none := by
  simp [Program.step,frame,table_at,header,fresh]

theorem trim (v : List Bool) :
    (wrap P).step (frame P 3 [] (false::v)) = .advance (frame P 3 [] v) none := by
  simp [Program.step,frame,table_at,header,aux,Vector.set_push]

theorem mark (v : List Bool) :
    (wrap P).step (frame P 3 [] (true::v)) = .advance (frame P 4 [] v) none := by
  simp [Program.step,frame,table_at,header,aux,Vector.set_push]

theorem backward (b : Bool) (u v : List Bool) :
    (wrap P).step (frame P 4 u (b::v)) =
      .advance (frame P (if b then 6 else 5) u v) none := by
  cases b <;> simp [Program.step,frame,table_at,header,aux,Vector.set_push]

theorem recover (b : Bool) (u v : List Bool) :
    (wrap P).step (frame P (if b then 6 else 5) u v) =
      .advance (frame P 4 (b::u) v) none := by
  cases b <;> simp [Program.step,frame,table_at,header,Vector.set_push,fresh,write]

theorem transfer (u : List Bool) :
    (wrap P).step (frame P 4 u []) = .advance (copied P (P.start u)) none := by
  simp [Program.step,frame,table_at,header,aux,copied,Program.start]

end OwfCommit.TapeSimulationFrames
