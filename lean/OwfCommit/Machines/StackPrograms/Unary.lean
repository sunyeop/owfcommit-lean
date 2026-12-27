import OwfCommit.Machines.StackPrograms.Branches

/-! Unary counters, consuming a delimiter when present. All bounds
include the last read on the empty or zero-terminated source stack. -/
namespace OwfCommit.StackProgramUnary

open UniformWordMachine StackProgramCode StackProgramBranches
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev ones (n : ℕ) : Word := List.replicate n true

theorem cons_ones (n : ℕ) : ones (n+1) = true :: ones n := List.replicate_succ
theorem ones_add (m n : ℕ) : ones (m+n) = ones m ++ ones n := List.replicate_add m n true

variable {S : Type} [DecidableEq S] {s a b : S} {σ : Bank S}

def wr (σ : Bank S) (s : S) (u : Word) := Function.update σ s u

@[simp] theorem wr_self (σ : Bank S) (i : S) (u : Word) : wr σ i u i = u :=
  Function.update_self _ _ _
@[simp] theorem wr_other (σ : Bank S) {i j : S} (u : Word) (h : j ≠ i) :
    wr σ i u j = σ j := Function.update_of_ne h _ _
@[simp] theorem wr_source (σ : Bank S) (i : S) : wr σ i (σ i) = σ := by
  funext j
  by_cases eq : j = i <;> simp [eq]
@[simp] theorem wr_twice (σ : Bank S) (i : S) (u v : Word) : wr (wr σ i u) i v = wr σ i v := by
  funext j
  by_cases eq : j = i <;> simp [eq]
theorem wr_comm (σ : Bank S) {i j : S} (h : i ≠ j) (u v : Word) :
    wr (wr σ i u) j v = wr (wr σ j v) i u := by
  funext k
  by_cases e : k = i
  · simp [e,h]
  by_cases f : k = j <;> simp [e,f,Ne.symm h]

theorem same_empty (h : σ s = []) : wr σ s [] = σ := by
  conv_lhs => arg 3; rw [← h]
  exact wr_source _ _

def clear (s : S) := unaryLoop s (idle S)
def move (s a : S) := unaryLoop s (put a true)
def fork (s a b : S) := unaryLoop s (StackProgramCode.seq (put a true) (put b true))
def printBack (s a : S) := unaryLoop s (StackProgramCode.seq (put a true) (out S true))

theorem erase {n : ℕ} (src : σ s = ones n) :
    Runs (clear s) σ (wr σ s []) [] (2*n+1) := by
  induction n generalizing σ with
  | zero =>
    change σ s = [] at src
    rw [same_empty src]
    exact repeat_empty src
  | succ n ih =>
    rw [cons_ones] at src
    have h := ih (σ := wr σ s (ones n)) (wr_self ..)
    rw [wr_twice] at h
    rw [show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    exact unary_more src (idle_run _) h

theorem move_digits {n : ℕ} {endMark rest : Word}
    (at_end : endMark = [] ∧ rest = [] ∨ endMark = false::rest)
    (ne : s ≠ a) (src : σ s = ones n ++ endMark) :
    Runs (move s a) σ (wr (wr σ s rest) a (ones n ++ σ a)) [] (2*n+1) := by
  induction n generalizing σ with
  | zero =>
    change σ s = endMark at src
    have e : wr (wr σ s rest) a (σ a) = wr σ s rest := by
      rw [wr_comm _ ne,wr_source]
    change Runs (move s a) σ (wr (wr σ s rest) a (σ a)) [] 1
    rw [e]
    rcases at_end with ⟨rfl,rfl⟩ | rfl
    · rw [same_empty src]
      exact repeat_empty src
    · exact repeat_zero src
  | succ n ih =>
    rw [cons_ones,List.cons_append] at src
    let u := wr σ s (ones n ++ endMark)
    let v := wr u a (true::u a)
    have tail := ih (σ := v) (by simp [v,u,ne])
    have eq : wr (wr v s rest) a (ones n ++ v a) =
        wr (wr σ s rest) a (ones (n+1) ++ σ a) := by
      have shift : ones (n+1) ++ σ a = ones n ++ true::σ a := by
        rw [ones_add,List.append_assoc]
        rfl
      simp only [v,u,wr_self,wr_other _ _ (Ne.symm ne),shift]
      rw [wr_comm _ (Ne.symm ne),wr_twice,wr_twice]
    rw [eq] at tail
    rw [show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    exact unary_more src (put_run _ _ _) tail

theorem move_all {n : ℕ} (ne : s ≠ a) (src : σ s = ones n) :
    Runs (move s a) σ (wr (wr σ s []) a (ones n ++ σ a)) [] (2*n+1) :=
  move_digits (endMark := []) (.inl ⟨rfl,rfl⟩) ne (by rw [src,List.append_nil])

theorem decode {n : ℕ} {tail : Word} (ne : s ≠ a) (src : σ s = ones n ++ false::tail) :
    Runs (move s a) σ (wr (wr σ s tail) a (ones n ++ σ a)) [] (2*n+1) :=
  move_digits (.inr rfl) ne src

end OwfCommit.StackProgramUnary
