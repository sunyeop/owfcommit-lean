import OwfCommit.Machines.WordAlgorithms.Join
import OwfCommit.Machines.StackPrograms.Copy

/-! Unary multiplication, powers of fixed exponent and polynomial fuel construction. -/
namespace OwfCommit.WordAlgorithmMul

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open WordAlgorithmFinite WordAlgorithmGrowth
open WordAlgorithmCalc WordAlgorithmMove StackProgramCompose
open WordAlgorithmSave WordAlgorithmFlush StackProgramEmbed
open WordAlgorithmInvoke
open WordAlgorithmJoin
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def collect (s k a b : ℕ) : Proc := unaryLoop k (StackProgramCopy.copy s a b)

theorem collect_run {σ : Mem} {s k a b n m : ℕ}
    (sk : s ≠ k) (sa : s ≠ a) (sb : s ≠ b) (ka : k ≠ a) (kb : k ≠ b) (ab : a ≠ b)
    (src : σ s = ones n) (num : σ k = ones m) (tmp : σ a = []) :
    Runs (collect s k a b) σ (wr (wr σ k []) b (ones (m*n) ++ σ b)) [] (m*(5*n+3)+1) := by
  induction m generalizing σ with
  | zero =>
    change σ k = [] at num
    rw [Nat.zero_mul,Nat.zero_mul,same_empty num]
    have e : ones 0 ++ σ b = σ b := rfl
    rw [e,wr_source]
    exact repeat_empty num
  | succ m ih =>
    rw [cons_ones] at num
    let u := wr σ k (ones m)
    let v := wr u b (ones n ++ σ b)
    have put := StackProgramCopy.copy_run (σ := u) (n := n) sa sb ab
      (by simp [u,sk,src]) (by simp [u,Ne.symm ka,tmp])
    rw [show u b = σ b by simp [u,Ne.symm kb]] at put
    have tail := ih (σ := v) (by simp [v,u,sb,sk,src])
      (by simp [v,u,kb]) (by simp [v,u,Ne.symm ka,ab,tmp])
    have eq : wr (wr v k []) b (ones (m*n) ++ v b) =
        wr (wr σ k []) b (ones ((m+1)*n) ++ σ b) := by
      unfold v u
      rw [wr_self,wr_comm _ (Ne.symm kb),wr_twice,wr_twice,Nat.succ_mul m,ones_add,List.append_assoc]
    rw [eq] at tail
    rw [show (m+1)*(5*n+3)+1 = 5*n+2+(m*(5*n+3)+1)+1 by ring]
    exact unary_more num put tail

def multiply (s k : ℕ) : Proc := collect s k (k+1) (k+2) ▷ₛ clear s ▷ₛ move (k+2) s

def charge (n m : ℕ) := m*(5*n+3)+1+(2*n+1+(2*(n*m)+1))

theorem multiply_run {σ : Mem} {s k n m : ℕ} (lt : s < k) (src : σ s = ones n) (free : Vacant σ k) :
    Runs (multiply s k) (wr σ k (ones m)) (wr σ s (ones (n*m))) [] (charge n m) := by
  have A := collect_run (σ := wr σ k (ones m)) (n := n) (m := m)
    (ne_of_lt lt) (by omega : s ≠ k+1) (by omega : s ≠ k+2)
    (by omega) (by omega) (by omega)
    (by simp [ne_of_lt lt,src]) (wr_self ..) (by simp [free (k+1) (by omega)])
  rw [wr_twice,same_empty (free k le_rfl),wr_other _ _ (by omega : k+2 ≠ k),
    free (k+2) (by omega),List.append_nil,Nat.mul_comm m n] at A
  let τ := wr σ (k+2) (ones (n*m))
  have sk : s ≠ k+2 := by omega
  have B := StackProgramUnary.erase (σ := τ) (s := s) (n := n) (by simp [τ,sk,src])
  have C := move_all (σ := wr τ s []) (n := n*m) (Ne.symm sk) (by simp [τ,Ne.symm sk])
  unfold τ at C
  rw [wr_self,List.append_nil,wr_comm (wr σ (k+2) (ones (n*m))) sk,wr_twice,
    wr_twice,same_empty (free (k+2) (by omega))] at C
  exact A.thenDo (B.thenDo C)

variable {X : Type} {r a b : X → ℕ} {u : X → Word}

theorem times (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Computes r u (digits fun x => a x * b x) := by
  have n := size input A
  have m := size input B
  have p : Poly r (fun x => charge (a x) (b x)) :=
    ((m.mul (((const r 5).mul n).add (const r 3))).add (const r 1)).add
      ((((const r 2).mul n).add (const r 1)).add (((const r 2).mul (n.mul m)).add (const r 1)))
  exact joined A B input p (fun s k lt => ⟨multiply s k,fun _ _ src free => multiply_run lt src free⟩)

theorem power (input : Fits r u) (A : Computes r u (digits a)) (n : ℕ) :
    Computes r u (digits fun x => (a x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using number input 1
  | succ n ih => simpa only [pow_succ] using times input ih A

theorem fuel (input : Fits r u) (A : Computes r u (digits a)) (c n : ℕ) :
    Computes r u (digits fun x => c*(a x+1)^n) :=
  times input (number input c) (power input (plus input A (number input 1)) n)

end OwfCommit.WordAlgorithmMul
