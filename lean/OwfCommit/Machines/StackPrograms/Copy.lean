import OwfCommit.Machines.StackPrograms.Unary

/-! Copies and serialized output of counters. A single temporary
stack is clean again at each return. -/
namespace OwfCommit.StackProgramCopy

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [DecidableEq S] {s a b : S} {σ : Bank S}

theorem shift (n : ℕ) (u : Word) : ones (n+1) ++ u = ones n ++ true::u := by
  rw [ones_add,List.append_assoc]
  rfl

theorem fork_run {n : ℕ} (sa : s ≠ a) (sb : s ≠ b) (ab : a ≠ b) (src : σ s = ones n) :
    Runs (fork s a b) σ (wr (wr (wr σ s []) a (ones n ++ σ a)) b (ones n ++ σ b)) []
      (3*n+1) := by
  induction n generalizing σ with
  | zero =>
    change σ s = [] at src
    have e : wr (wr σ a (σ a)) b (σ b) = σ := by rw [wr_source,wr_source]
    rw [same_empty src]
    change Runs (fork s a b) σ (wr (wr σ a (σ a)) b (σ b)) [] 1
    rw [e]
    exact repeat_empty src
  | succ n ih =>
    rw [cons_ones] at src
    let u := wr σ s (ones n)
    let v := wr u a (true::u a)
    let w := wr v b (true::v b)
    have tail := ih (σ := w) (by simp [w,v,u,sa,sb])
    have eq : wr (wr (wr w s []) a (ones n ++ w a)) b (ones n ++ w b) =
        wr (wr (wr σ s []) a (ones (n+1) ++ σ a)) b (ones (n+1) ++ σ b) := by
      funext i
      by_cases ix : i = b
      · simp [ix,w,v,u,Ne.symm ab,Ne.symm sb,shift]
      by_cases iy : i = a
      · simp [iy,w,v,u,ab,Ne.symm sa,shift]
      by_cases iz : i = s <;> simp [w,v,u,ix,iy,iz,sa,sb]
    rw [eq] at tail
    rw [show 3*(n+1)+1 = (1+1)+(3*n+1)+1 by omega]
    exact unary_more src ((put_run u a true).thenDo (put_run v b true)) tail

theorem print_run {n : ℕ} (ne : s ≠ a) (src : σ s = ones n) :
    Runs (printBack s a) σ (wr (wr σ s []) a (ones n ++ σ a)) (ones n) (3*n+1) := by
  induction n generalizing σ with
  | zero =>
    change σ s = [] at src
    rw [same_empty src]
    change Runs (printBack s a) σ (wr σ a (σ a)) [] 1
    rw [wr_source]
    exact repeat_empty src
  | succ n ih =>
    rw [cons_ones] at src
    let u := wr σ s (ones n)
    let v := wr u a (true::u a)
    have tail := ih (σ := v) (by simp [v,u,ne])
    have eq : wr (wr v s []) a (ones n ++ v a) =
        wr (wr σ s []) a (ones (n+1) ++ σ a) := by
      simp only [v,u,wr_self,wr_other _ _ (Ne.symm ne),shift]
      rw [wr_comm _ (Ne.symm ne),wr_twice,wr_twice]
    rw [eq] at tail
    rw [show 3*(n+1)+1 = (1+1)+(3*n+1)+1 by omega]
    exact unary_more src ((put_run u a true).thenDo (out_run v true)) tail

def copy (s a b : S) := move s a ▷ₛ fork a s b
def display (s a : S) := move s a ▷ₛ printBack a s

theorem move_unary_and_restore {n : ℕ} (ne : s ≠ a) (src : σ s = ones n) (clean : σ a = []) :
    let u := wr (wr σ s []) a (ones n)
    Runs (move s a) σ u [] (2*n+1) ∧ wr (wr u a []) s (ones n ++ u s) = σ := by
  dsimp only
  constructor
  · simpa only [clean,List.append_nil] using move_all ne src
  · simp only [wr_twice,wr_other _ _ ne,wr_self,List.append_nil]
    rw [wr_comm _ ne,same_empty clean,wr_twice,← src,wr_source]

theorem copy_run {n : ℕ} (sa : s ≠ a) (sb : s ≠ b) (ab : a ≠ b)
    (src : σ s = ones n) (clean : σ a = []) :
    Runs (copy s a b) σ (wr σ b (ones n ++ σ b)) [] (5*n+2) := by
  obtain ⟨moved,eq⟩ := move_unary_and_restore sa src clean
  let u := wr (wr σ s []) a (ones n)
  have h := moved.thenDo (fork_run (σ := u) (Ne.symm sa) ab sb (n := n) (wr_self ..))
  have ed : u b = σ b := by simp [u,Ne.symm ab,Ne.symm sb]
  rw [show 5*n+2 = (2*n+1)+(3*n+1) by omega]
  rwa [show wr (wr u a []) s (ones n ++ u s) = σ from eq,ed] at h

theorem display_run {n : ℕ} (ne : s ≠ a) (src : σ s = ones n) (clean : σ a = []) :
    Runs (display s a) σ σ (ones n) (5*n+2) := by
  obtain ⟨moved,eq⟩ := move_unary_and_restore ne src clean
  let u := wr (wr σ s []) a (ones n)
  have h := moved.thenDo (print_run (σ := u) (Ne.symm ne) (n := n) (wr_self ..))
  rw [show 5*n+2 = (2*n+1)+(3*n+1) by omega]
  rwa [show wr (wr u a []) s (ones n ++ u s) = σ from eq] at h

end OwfCommit.StackProgramCopy
