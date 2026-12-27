import OwfCommit.Machines.WordAlgorithms.Sub
import OwfCommit.Machines.StackPrograms.Copy

/-! Read word lengths and reverse strings with clean local counters. -/
namespace OwfCommit.WordAlgorithmLength

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open WordAlgorithmFinite WordAlgorithmGrowth
open WordAlgorithmCalc WordAlgorithmMove StackProgramCompose
open WordAlgorithmSave WordAlgorithmFlush StackProgramEmbed
open WordAlgorithmInvoke
open WordAlgorithmJoin
open WordAlgorithmSub WordAlgorithmRelease
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def countBits (s k : ℕ) : Proc := drain s (fun _ => put k true)

theorem count_run {σ : Mem} {s k : ℕ} {w : Word} (ne : s ≠ k) (src : σ s = w) :
    Runs (countBits s k) σ (wr (wr σ s []) k (ones w.length ++ σ k)) [] (2*w.length+1) := by
  induction w generalizing σ with
  | nil =>
    rw [same_empty src]
    change Runs _ _ (wr σ k (σ k)) _ _
    rw [wr_source]
    exact repeat_empty src
  | cons b w ih =>
    let u := wr σ s w
    let v := wr u k (true::u k)
    have tail := ih (σ := v) (by simp [v,u,ne])
    have eq : wr (wr v s []) k (ones w.length ++ v k) =
        wr (wr σ s []) k (ones (w.length+1) ++ σ k) := by
      simp only [v,u,wr_self,wr_other _ _ (Ne.symm ne),StackProgramCopy.shift]
      rw [wr_comm _ (Ne.symm ne),wr_twice,wr_twice]
    rw [List.length_cons,show 2*(w.length+1)+1 = 1+(2*w.length+1)+1 by omega]
    rw [eq] at tail
    exact drain_more (f := fun _ => put k true) src (put_run _ _ _) tail

variable {X : Type} {r : X → ℕ} {u v : X → Word}

theorem length (input : Fits r u) :
    Computes r u (digits fun x => (u x).length) := by
  refine ⟨_,((const r 4).mul input).add (const r 2),?_⟩
  intro s k lt
  refine ⟨countBits s k ▷ₛ move k s,?_⟩
  intro x σ src free
  have ne := ne_of_lt lt
  have A := count_run ne src
  rw [free k le_rfl,List.append_nil] at A
  have B := move_all (σ := wr (wr σ s []) k (ones (u x).length))
    (n := (u x).length) (Ne.symm ne) (wr_self ..)
  rw [wr_other _ _ ne,wr_self,List.append_nil,wr_twice,wr_comm _ ne [] [],
    same_empty (free k le_rfl),wr_twice] at B
  exact (A.thenDo B).weaken (by dsimp only; omega)

theorem reverse (input : Fits r u) : Computes r u (fun x => (u x).reverse) := by
  refine ⟨_,((const r 6).mul input).add (const r 3),?_⟩
  intro s k lt
  refine ⟨reverseOnto s k ▷ₛ prepend k (k+1) s,?_⟩
  intro x σ src free
  have ne := ne_of_lt lt
  have A := reverse_run ne src
  rw [free k le_rfl,List.append_nil] at A
  let τ := wr (wr σ s []) k (u x).reverse
  have B := prepend_run (σ := τ) (x := (u x).reverse)
    (by omega : k ≠ k+1) (Ne.symm ne) (by omega : k+1 ≠ s)
    (wr_self ..) (by simp [τ,show k+1 ≠ s by omega,free (k+1) (by omega)])
  unfold τ at B
  rw [wr_other _ _ ne,wr_self,List.append_nil,wr_twice,wr_comm _ ne [] [],
    same_empty (free k le_rfl),wr_twice,List.length_reverse] at B
  exact (A.thenDo B).weaken (by dsimp only; omega)

end OwfCommit.WordAlgorithmLength
