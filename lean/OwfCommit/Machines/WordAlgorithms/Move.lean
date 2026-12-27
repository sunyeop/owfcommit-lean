import OwfCommit.Machines.StackPrograms.Unary

/-! Copy, erase and emit arbitrary strings with explicit length bounds. -/
namespace OwfCommit.WordAlgorithmMove

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [DecidableEq S] {s a b : S} {σ : Bank S}

def remove (s : S) := drain s (fun _ => idle S)

def reverseOnto (s a : S) := drain s (put a)

def fan (s a b : S) := drain s (fun x => put a x ▷ₛ put b x)

def emitAll (s : S) := drain s (out S)

theorem remove_run {u : Word} (src : σ s = u) :
    Runs (remove s) σ (wr σ s []) [] (2*u.length+1) := by
  induction u generalizing σ with
  | nil =>
    rw [same_empty src]
    exact repeat_empty src
  | cons x u ih =>
    have go := ih (σ := wr σ s u) (wr_self ..)
    rw [wr_twice] at go
    rw [List.length_cons,show 2*(u.length+1)+1 = 1+(2*u.length+1)+1 by omega]
    exact drain_more src (idle_run _) go

theorem emitAll_run {u : Word} (src : σ s = u) :
    Runs (emitAll s) σ (wr σ s []) u (2*u.length+1) := by
  induction u generalizing σ with
  | nil =>
    rw [same_empty src]
    exact repeat_empty src
  | cons x u ih =>
    have go := ih (σ := wr σ s u) (wr_self ..)
    rw [wr_twice] at go
    rw [List.length_cons,show 2*(u.length+1)+1 = 1+(2*u.length+1)+1 by omega]
    exact drain_more (f := out S) (w := [x]) src (out_run _ _) go

theorem reverse_run {x : Word} (ne : s ≠ a) (src : σ s = x) :
    Runs (reverseOnto s a) σ (wr (wr σ s []) a (x.reverse ++ σ a)) [] (2*x.length+1) := by
  induction x generalizing σ with
  | nil =>
    rw [same_empty src,List.reverse_nil,List.nil_append,wr_source]
    exact repeat_empty src
  | cons z x ih =>
    let u := wr σ s x
    let v := wr u a (z::u a)
    have tail := ih (σ := v) (by simp [v,u,ne])
    have eq : wr (wr v s []) a (x.reverse ++ v a) =
        wr (wr σ s []) a ((z::x).reverse ++ σ a) := by
      simp only [v,u,wr_self,wr_other _ _ (Ne.symm ne),List.reverse_cons,List.append_assoc,
        List.cons_append,List.nil_append]
      rw [wr_comm _ (Ne.symm ne),wr_twice,wr_twice]
    rw [eq] at tail
    rw [List.length_cons,show 2*(x.length+1)+1 = 1+(2*x.length+1)+1 by omega]
    exact drain_more (f := put a) src (put_run u a z) tail

theorem fan_run {x : Word} (sa : s ≠ a) (sb : s ≠ b) (ab : a ≠ b) (src : σ s = x) :
    Runs (fan s a b) σ (wr (wr (wr σ s []) a (x.reverse ++ σ a)) b (x.reverse ++ σ b)) []
      (3*x.length+1) := by
  induction x generalizing σ with
  | nil =>
    rw [same_empty src,List.reverse_nil,List.nil_append,List.nil_append,wr_source,wr_source]
    exact repeat_empty src
  | cons z x ih =>
    let u := wr σ s x
    let v := wr u a (z::u a)
    let w := wr v b (z::v b)
    have tail := ih (σ := w) (by simp [w,v,u,sa,sb])
    have eq : wr (wr (wr w s []) a (x.reverse ++ w a)) b (x.reverse ++ w b) =
        wr (wr (wr σ s []) a ((z::x).reverse ++ σ a)) b ((z::x).reverse ++ σ b) := by
      funext i
      by_cases ix : i = b
      · simp [ix,w,v,u,Ne.symm ab,Ne.symm sb,List.append_assoc]
      by_cases iy : i = a
      · simp [iy,w,v,u,ab,Ne.symm sa,List.append_assoc]
      by_cases iz : i = s <;> simp [w,v,u,ix,iy,iz,sa,sb]
    rw [eq] at tail
    rw [List.length_cons,show 3*(x.length+1)+1 = (1+1)+(3*x.length+1)+1 by omega]
    exact drain_more (f := fun v => put a v ▷ₛ put b v) src
      ((put_run u a z).thenDo (put_run v b z)) tail

def duplicate (s a b : S) := reverseOnto s a ▷ₛ fan a s b

theorem duplicate_run {x : Word} (sa : s ≠ a) (sb : s ≠ b) (ab : a ≠ b)
    (src : σ s = x) (clean : σ a = []) :
    Runs (duplicate s a b) σ (wr σ b (x ++ σ b)) [] (5*x.length+2) := by
  let u := wr (wr σ s []) a x.reverse
  have first := reverse_run sa src
  rw [clean,List.append_nil] at first
  have second := fan_run (σ := u) (x := x.reverse) (Ne.symm sa) ab sb (wr_self ..)
  have ea : wr (wr u a []) s (x.reverse.reverse ++ u s) = σ := by
    simp only [u,wr_twice,wr_other _ _ sa,wr_self,List.append_nil,List.reverse_reverse]
    rw [wr_comm _ sa,same_empty clean,wr_twice,← src,wr_source]
  have eb : u b = σ b := by simp [u,Ne.symm ab,Ne.symm sb]
  rw [ea,eb,List.length_reverse,List.reverse_reverse] at second
  rw [show 5*x.length+2 = 2*x.length+1+(3*x.length+1) by omega]
  exact first.thenDo second

def prepend (s a b : S) := reverseOnto s a ▷ₛ reverseOnto a b

theorem prepend_run {x : Word} (sa : s ≠ a) (sb : s ≠ b) (ab : a ≠ b)
    (src : σ s = x) (clean : σ a = []) :
    Runs (prepend s a b) σ (wr (wr σ s []) b (x ++ σ b)) [] (4*x.length+2) := by
  let u := wr (wr σ s []) a x.reverse
  have first := reverse_run sa src
  rw [clean,List.append_nil] at first
  have second := reverse_run (σ := u) (x := x.reverse) ab (wr_self ..)
  have eq : wr u a [] = wr σ s [] := by
    unfold u
    rw [wr_twice,wr_comm _ sa,same_empty clean]
  have eb : u b = σ b := by simp [u,Ne.symm ab,Ne.symm sb]
  rw [eq,eb,List.length_reverse,List.reverse_reverse] at second
  rw [show 4*x.length+2 = 2*x.length+1+(2*x.length+1) by omega]
  exact first.thenDo second

end OwfCommit.WordAlgorithmMove
