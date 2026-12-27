import OwfCommit.Machines.WordAlgorithms.Loop
import OwfCommit.Machines.WordAlgorithms.Pair
import OwfCommit.Machines.StackPrograms.Split

/-! Half rounded up and bit-valued tests for arithmetic loops. -/
namespace OwfCommit.WordAlgorithmCompare

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open WordAlgorithmFinite WordAlgorithmGrowth
open WordAlgorithmCalc WordAlgorithmMove StackProgramCompose
open WordAlgorithmSave WordAlgorithmFlush StackProgramEmbed
open WordAlgorithmInvoke
open WordAlgorithmJoin
open WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair StackProgramSplit
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def halfOp (s k : ℕ) := halves s k (k+1) ▷ₛ clear (k+1) ▷ₛ move k s

theorem half_run {σ : Mem} {s k n : ℕ} (lt : s < k) (src : σ s = ones n)
    (free : Vacant σ k) : Runs (halfOp s k) σ (wr σ s (ones ((n+1)/2))) [] (6*n+3) := by
  have sk := ne_of_lt lt
  have sk' : s ≠ k+1 := by omega
  have kk' : k ≠ k+1 := by omega
  have A := halves_run sk sk' kk' n src
  rw [both,free _ le_rfl,free (k+1) (by omega),List.append_nil,List.append_nil] at A
  let v := wr (wr σ s []) k (ones ((n+1)/2))
  have room : v (k+1) = [] := by simp [v,Ne.symm sk',free (k+1) (by omega)]
  have B := StackProgramUnary.erase (σ := wr v (k+1) (ones (n/2))) (s := k+1) (n := n/2)
    (wr_self ..)
  rw [wr_twice,same_empty room] at B
  have C := move_all (σ := v) (n := (n+1)/2) (Ne.symm sk) (wr_self ..)
  unfold v at C
  rw [wr_other _ _ sk,wr_self,List.append_nil,wr_twice,wr_comm _ sk [] [],
    same_empty (free k le_rfl),wr_twice] at C
  exact (A.thenDo (B.thenDo C)).weaken (by omega)

variable {X : Type} {r a b : X → ℕ} {u v w : X → Word}

theorem half (input : Fits r u) (A : Computes r u (digits a)) :
    Computes r u (digits fun x => (a x+1)/2) := by
  apply A.seq
  have p := ((const r 6).mul (size input A)).add (const r 3)
  exact ⟨_,p,fun s k lt => ⟨halfOp s k,fun _ _ src h => half_run lt src h⟩⟩

theorem selectWord (input : Fits r u) (A : Computes r u (digits a))
    (Y : Computes r u v) (N : Computes r u w) :
    Computes r u (fun x => if 0 < a x then v x else w x) := by
  apply WordAlgorithmChoose.choose input A
  · exact (Y.restrict (Subtype.val (p := fun x => 0 < a x))).output
      fun x => (ite_eq_left x.property).symm
  · exact (N.restrict (Subtype.val (p := fun x => a x = 0))).output fun x =>
      (ite_eq_right (show ¬ 0 < a x.val by have := x.property; omega)).symm

theorem positive (input : Fits r u) (A : Computes r u (digits a)) :
    Computes r u (digits fun x => if 0 < a x then 1 else 0) := by
  apply (selectWord input A (number input 1) (number input 0)).output
  intro x
  dsimp only [digits]
  split <;> rfl

end OwfCommit.WordAlgorithmCompare
