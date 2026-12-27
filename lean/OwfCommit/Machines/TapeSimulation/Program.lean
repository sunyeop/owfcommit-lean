import OwfCommit.Machines.UniformWordMachine

/-! A finite wrapper which deletes the last one and all subsequent
zeros before handing stack zero to an arbitrary existing transducer.
The old program's stack addresses remain unchanged. -/
namespace OwfCommit.TapeSimulationProgram

open UniformWordMachine
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (P : Program)

abbrev S := Fin (P.extraStacks+1+1)
abbrev L := Fin (7+(P.extraLabels+1))
abbrev Op := Instruction (S P) (L P)

def pc (i : Fin 7) : L P := Fin.castAdd (P.extraLabels+1) i
def entry (i : Fin (P.extraLabels+1)) : L P := Fin.natAdd 7 i
def aux : S P := Fin.last (P.extraStacks+1)

def embed : Instruction (Fin (P.extraStacks+1)) (Fin (P.extraLabels+1)) → Op P
  | .halt => .halt
  | .jump j => .jump (entry P j)
  | .push s b j => .push s.castSucc b (entry P j)
  | .pop s x y z => .pop s.castSucc (entry P x) (entry P y) (entry P z)
  | .emit b j => .emit b (entry P j)

/-- States 0–2 reverse the input into a new stack, 3 scans back
to the last one, and 4–6 return the surviving prefix in its old order. -/
def header : Fin 7 → Op P
  | 0 => .pop 0 (pc P 3) (pc P 1) (pc P 2)
  | 1 => .push (aux P) false (pc P 0)
  | 2 => .push (aux P) true (pc P 0)
  | 3 => .pop (aux P) (entry P 0) (pc P 3) (pc P 4)
  | 4 => .pop (aux P) (entry P 0) (pc P 5) (pc P 6)
  | 5 => .push 0 false (pc P 4)
  | 6 => .push 0 true (pc P 4)

def table : L P → Op P := Fin.addCases (header P) (fun j => embed P (P.table[j.val]'j.isLt))

def wrap : Program where
  extraStacks := P.extraStacks+1
  extraLabels := 7+P.extraLabels
  table := Vector.ofFn (table P)

theorem table_entry (j : Fin (P.extraLabels+1)) :
    (wrap P).table[(entry P j).val]'(entry P j).isLt = embed P (P.table[j.val]'j.isLt) := by
  change (Vector.ofFn (table P))[(entry P j).val] = _
  rw [Vector.getElem_ofFn]
  change table P (entry P j) = _
  rw [table,entry,Fin.addCases_right]

theorem table_header (i : Fin 7) :
    (wrap P).table[(pc P i).val]'(pc P i).isLt = header P i := by
  change (Vector.ofFn (table P))[(pc P i).val] = _
  rw [Vector.getElem_ofFn]
  change table P (pc P i) = _
  rw [table,pc,Fin.addCases_left]

def copied (c : Config P) : Config (wrap P) := ⟨entry P c.label,c.cells.push []⟩

def copiedStep : Transition P → Transition (wrap P)
  | .halt => .halt
  | .advance c b => .advance (copied P c) b

theorem copy_step (c : Config P) : (wrap P).step (copied P c) = copiedStep P (P.step c) := by
  unfold Program.step copied
  simp only [table_entry]
  cases h : P.table[c.label.val]'c.label.isLt with
  | halt => rfl
  | jump => rfl
  | emit => rfl
  | push s b j =>
    simp only [embed,Fin.val_castSucc,
      Vector.set_push,dite_eq_left s.isLt]
    erw [Vector.getElem_push_lt s.isLt]
    rfl
  | pop s x y z =>
    simp only [embed,Fin.val_castSucc]
    erw [Vector.getElem_push_lt s.isLt]
    cases rest : c.cells[s.val]'s.isLt with
    | nil => rfl
    | cons b bs =>
      simp only [Vector.set_push,dite_eq_left s.isLt]
      cases b <;> rfl

theorem copy_eval (t : ℕ) (c : Config P) :
    (wrap P).eval t (copied P c) = P.eval t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Program.eval,Program.eval,copy_step]
    cases P.step c with
    | halt => rfl
    | advance next b =>
      simp only [copiedStep,ih]

end OwfCommit.TapeSimulationProgram
