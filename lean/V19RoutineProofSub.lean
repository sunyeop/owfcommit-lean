import V19RoutineProofJoin

/-! Saturating subtraction by paired pops. Comparison and maximum use the leftover count. -/
namespace OwfCommit.V19RoutineProofSub

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofLower
open V19StackProofRoute
open V19RoutineProofFinite V19RoutineProofGrowth
open V19RoutineProofCalc V19RoutineProofMove V19StackProofCompose
open V19RoutineProofSave V19RoutineProofFlush V19StackProofEmbed
open V19RoutineProofInvoke
open V19RoutineProofJoin
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def tick (s : ℕ) : Proc := branch s (fun _ => idle ℕ)

def subtract (s k : ℕ) : Proc := unaryLoop k (tick s)

variable {σ : Mem} {s k n m : ℕ}

theorem tick_run (src : σ s = ones n) : Runs (tick s) σ (wr σ s (ones (n-1))) [] 2 := by
  cases n with
  | zero =>
    change σ s = [] at src
    change Runs (tick s) σ (wr σ s []) [] 2
    rw [same_empty src]
    exact branch_empty (f := fun _ => idle ℕ) src (idle_run _)
  | succ n =>
    rw [cons_ones] at src
    exact branch_pop (f := fun _ => idle ℕ) src (idle_run _)

theorem sub_loop (ne : s ≠ k) (src : σ s = ones n) (num : σ k = ones m) :
    Runs (subtract s k) σ (wr (wr σ k []) s (ones (n-m))) [] (3*m+1) := by
  induction m generalizing σ n with
  | zero =>
    change σ k = [] at num
    rw [Nat.sub_zero,same_empty num,← src,wr_source]
    exact repeat_empty num
  | succ m ih =>
    rw [cons_ones] at num
    let u := wr σ k (ones m)
    let v := wr u s (ones (n-1))
    have first := tick_run (σ := u) (s := s) (n := n) (by simp [u,ne,src])
    have tail := ih (σ := v) (n := n-1) (wr_self ..) (by simp [v,u,Ne.symm ne])
    have same : wr (wr v k []) s (ones (n-1-m)) = wr (wr σ k []) s (ones (n-(m+1))) := by
      unfold v u
      rw [wr_comm _ ne,wr_twice,wr_twice,show n-1-m = n-(m+1) by omega]
    rw [same] at tail
    rw [show 3*(m+1)+1 = 2+(3*m+1)+1 by omega]
    exact unary_more num first tail

theorem subtract_run (ne : s ≠ k) (src : σ s = ones n) (empty : σ k = []) (m : ℕ) :
    Runs (subtract s k) (wr σ k (ones m)) (wr σ s (ones (n-m))) [] (3*m+1) := by
  have go := sub_loop (σ := wr σ k (ones m)) (n := n) (m := m) ne (by simp [ne,src]) (wr_self ..)
  rwa [wr_twice,same_empty empty] at go

variable {X : Type} {r a b : X → ℕ} {u : X → Word}

theorem minus (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Computes r u (digits fun x => a x - b x) := by
  apply joined A B input (((const r 3).mul (size input B)).add (const r 1))
  intro s k lt
  exact ⟨subtract s k,fun x _ src h => subtract_run (ne_of_lt lt) src (h k le_rfl) (b x)⟩

theorem maximum (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Computes r u (digits fun x => Nat.max (a x) (b x)) := by
  apply (plus input (minus input A B) B).output
  intro x
  change ones (a x-b x+b x) = ones (max (a x) (b x))
  congr 1
  omega

end OwfCommit.V19RoutineProofSub
