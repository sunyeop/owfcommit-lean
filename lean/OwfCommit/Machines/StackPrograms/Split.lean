import OwfCommit.Machines.StackPrograms.Copy

/-! Split a unary count in alternating order. The left counter
receives the extra digit on odd inputs. -/
namespace OwfCommit.StackProgramSplit

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [DecidableEq S] {s a b : S} {σ : Bank S}

def takeSecond (s b : S) := test s (idle S) (idle S) (put b true)
def halves (s a b : S) := unaryLoop s (put a true ▷ₛ takeSecond s b)

def both (σ : Bank S) (s a b : S) (n : ℕ) :=
  wr (wr (wr σ s []) a (ones ((n+1)/2) ++ σ a)) b (ones (n/2) ++ σ b)

theorem when_nil (b : S) (e : σ s = []) : Runs (takeSecond s b) σ σ [] 2 :=
  branch_empty (f := fun p => p.elim (idle S) (fun v => if v then put b true else idle S)) e
    (idle_run σ)

theorem when_pos {w : Word} (ne : s ≠ b) (e : σ s = true::w) :
    Runs (takeSecond s b) σ (wr (wr σ s w) b (true::σ b)) [] 2 := by
  have k := put_run (wr σ s w) b true
  rw [wr_other _ _ (Ne.symm ne)] at k
  exact branch_pop (f := fun p => p.elim (idle S) (fun v => if v then put b true else idle S)) e k

theorem halves_run (sa : s ≠ a) (sb : s ≠ b) (ab : a ≠ b) (n : ℕ) (src : σ s = ones n) :
    Runs (halves s a b) σ (both σ s a b n) [] (4*n+1) := by
  induction n using Nat.strong_induction_on generalizing σ with
  | h n ih =>
    match n with
    | 0 =>
      change σ s = [] at src
      have eq : both σ s a b 0 = σ := by
        unfold both
        rw [same_empty src]
        change wr (wr σ a (σ a)) b (σ b) = _
        rw [wr_source,wr_source]
      rw [eq]
      exact repeat_empty src
    | 1 =>
      let u := wr σ s []
      let v := wr u a (true :: u a)
      have hd : v s = [] := by simp [v,u,sa]
      have k : Runs (halves s a b) v v [] 1 := repeat_empty hd
      have e : both σ s a b 1 = v := by
        change wr (wr u a (true::σ a)) b (σ b) = _
        have t : v b = σ b := by simp [v,u,Ne.symm sb,Ne.symm ab]
        have j : u a = σ a := wr_other _ _ (Ne.symm sa)
        rw [← j,← t]
        exact wr_source v _
      rw [e]
      exact unary_more (a := []) src ((put_run u _ _).thenDo (when_nil b hd)) k
    | n+2 =>
      rw [cons_ones,cons_ones] at src
      let u := wr σ s (true::ones n)
      let v := wr u a (true::u a)
      let w := wr (wr v s (ones n)) b (true::v b)
      have hd : v s = true::ones n := by simp [v,u,sa]
      have hs : w s = ones n := by simp [w,sb]
      have q := ih n (by omega) hs
      have e : both w s a b n = both σ s a b (n+2) := by
        unfold both
        rw [show (n+2+1)/2 = (n+1)/2+1 by omega,show (n+2)/2 = n/2+1 by omega,
          shift,shift]
        funext i
        by_cases x : i = b
        · simp [x,w,v,u,Ne.symm ab,Ne.symm sb]
        by_cases y : i = a
        · simp [y,w,v,u,ab,Ne.symm sa]
        by_cases z : i = s <;> simp [w,v,u,x,y,z,sa,sb]
      rw [e] at q
      exact (unary_more src ((put_run u a true).thenDo (when_pos sb hd)) q).weaken (by omega)

end OwfCommit.StackProgramSplit
