import OwfCommit.Simulation.PhaseCompiler.Body

/-! Run the fixed loop on all pending nodes and charge internal nodes to emitted gates. -/
namespace OwfCommit.RewindCompilerWalk

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
open RewindCompilerBank
open RewindCompilerTree RewindCompilerAtoms
open RewindCompilerFrame RewindCompilerBits FiniteGateSet
open RewindCompilerChildren RewindCompilerBody
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def Prefix (inv : Bool) (p t : ℕ) (jobs out : Word) (ticks : ℕ) : Prop :=
  ∀ (u w : Word) (τ : Bank Cell) (z : Word) (k : ℕ),
    Runs (walk inv) (bank (base p t) u w) τ z k →
    Runs (walk inv) (bank (base p t) u (jobs ++ w)) τ (out ++ z) (ticks+k)

variable {inv : Bool} {p t q : ℕ} {a b x y : Word} {k l : ℕ}

theorem Prefix.join (A : Prefix inv p t a x k) (B : Prefix inv p t b y l) :
    Prefix inv p t (a++b) (x++y) (k+l) := by
  intro u w τ z r rest
  rw [List.append_assoc,List.append_assoc,Nat.add_assoc]
  exact A _ _ _ _ _ (B _ _ _ _ _ rest)

theorem Prefix.quad (A : Prefix inv p t a x k) (B : Prefix inv p t b y l) :
    Prefix inv p t (four inv a b) (four inv x y) (k+l+k+l) := by
  cases inv
  · exact ((A.join B).join A).join B
  · rw [show k+l+k+l = l+k+l+k by omega]
    exact ((B.join A).join B).join A

def perNode (q : ℕ) := 256*q+110
def weight (N : Node) := 2*N.gates.length-1

theorem weight_split {N : Node} (big : 2 ≤ N.count) :
    1 + (weight N.left + weight N.right + weight N.left + weight N.right) ≤ weight N := by
  have a := RewindCompilerTree.nonempty N.left
  have b := RewindCompilerTree.nonempty N.right
  unfold weight
  rw [gates_many big]
  simp only [List.length_append]
  omega

theorem four_bits {N : Node} (big : 2 ≤ N.count) (inv : Bool) :
    traceBits inv N.gates = four inv (traceBits inv N.left.gates) (traceBits inv N.right.gates) := by
  rw [gates_many big]
  cases inv <;> simp [four,append_fwd,append_rev,List.append_assoc]

theorem traverse (N : Node) (h : N.Fits q) (hp : p ≤ q) (ht : t ≤ q) (inv : Bool) :
    Prefix inv p t (frame N) (traceBits inv N.gates) (weight N * perNode q) := by
  induction N using (measure fun M : Node => M.count).wf.induction with
  | h N ih =>
    intro u w τ z k rest
    by_cases big : 2 ≤ N.count
    · have A := ih N.left (smaller N big).1 (stays h).1
      have B := ih N.right (smaller N big).2 (stays h).2
      have tail := (A.quad B) _ _ _ _ _ rest
      rw [four_bits big]
      have step := drop_job (big_run h hp ht big inv u w) tail
        (w' := frame N ++ w) rfl
      apply step.weaken
      have total := Nat.mul_le_mul_right (perNode q) (weight_split big)
      simp only [Nat.add_mul,Nat.one_mul,perNode] at total ⊢
      omega
    · have step := drop_job (small_run h hp ht (by omega) inv u w) rest
        (w' := frame N ++ w) rfl
      apply step.weaken
      have pos := RewindCompilerTree.nonempty N
      have one : 1 ≤ weight N := by unfold weight; omega
      have bound := Nat.mul_le_mul_right (perNode q) one
      rw [Nat.one_mul] at bound
      unfold perNode at *
      omega

theorem walk_run (N : Node) (h : N.Fits q) (hp : p ≤ q) (ht : t ≤ q)
    (inv : Bool) (u : Word) :
    Runs (walk inv) (bank (base p t) u (frame N)) (bank (base p t) u [])
      (traceBits inv N.gates) (weight N * perNode q + 1) := by
  have tail : Runs (walk inv) (bank (base p t) u []) (bank (base p t) u []) [] 1 :=
    repeat_empty rfl
  simpa only [List.append_nil] using traverse N h hp ht inv u [] _ [] 1 tail

theorem root_run (p t : ℕ) (h : 0 < t) (inv : Bool) (u : Word) :
    Runs (walk inv) (bank (base p t) u (frame (root p t))) (bank (base p t) u [])
      (traceBits inv (root p t).gates) (2*(t+1)^3 * perNode (p+t+2) + 1) := by
  apply (walk_run _ (root_fits p t h) (by omega : p ≤ p+t+2) (by omega : t ≤ p+t+2) inv u).weaken
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  have := root_length p t h
  unfold weight
  omega

end OwfCommit.RewindCompilerWalk
