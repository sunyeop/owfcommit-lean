import OwfCommit.Machines.WordAlgorithms.Choose
import OwfCommit.Machines.WordAlgorithms.Mul

/-! Uniform iteration with a reusable body and bounds on the states actually visited. -/
namespace OwfCommit.WordAlgorithmLoop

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word}

abbrev Range (n : X → ℕ) := (x : X) × Fin (n x)

def Advances (r n : X → ℕ) (state : X → ℕ → Word) : Prop :=
  Computes (fun i : Range n => r i.1)
    (fun i => state i.1 i.2.val) (fun i => state i.1 (i.2.val+1))

theorem repeat_spec {C : Proc} {s k : ℕ} (lt : s < k) (v : ℕ → Word) (n t : ℕ)
    (step : ∀ i < n, ∀ σ, σ s = v i → Vacant σ (k+1) →
      Runs C σ (wr σ s (v (i+1))) [] t)
    (m i : ℕ) (left : i+m = n) (σ : Mem) (src : σ s = v i) (free : Vacant σ k) :
    Runs (unaryLoop k C) (wr σ k (ones m)) (wr σ s (v n)) [] (m*(t+1)+1) := by
  induction m generalizing i σ with
  | zero =>
    have eq : i = n := by omega
    subst i
    rw [Nat.zero_mul,← src,wr_source,show ones 0 = [] from rfl,same_empty (free k le_rfl)]
    exact repeat_empty (free k le_rfl)
  | succ m ih =>
    have h := step i (by omega) (wr σ k (ones m)) (by simp [ne_of_lt lt,src]) (free.push _)
    rw [wr_comm _ (ne_of_gt lt)] at h
    have tail := ih (i+1) (by omega) (wr σ s (v (i+1))) (wr_self ..) (free.write lt _)
    rw [wr_twice] at tail
    rw [show (m+1)*(t+1)+1 = t+(m*(t+1)+1)+1 by ring]
    apply unary_more (a := ones m) (τ := wr (wr σ s (v (i+1))) k (ones m)) (w := []) (z := [])
    · rw [wr_self,cons_ones]
    · change Runs _ (wr (wr σ k (ones (m+1))) k (ones m)) _ _ _
      rwa [wr_twice]
    · exact tail

theorem iterate {state : X → ℕ → Word} (input : Fits r u)
    (initStep : Computes r u (fun x => state x 0)) (count : Computes r u (digits n))
    (step : Advances r n state) : Computes r u (fun x => state x (n x)) := by
  obtain ⟨a,d,action⟩ := clock step
  have duration : Poly r (fun x => a*(r x+1)^d) := ⟨a,d,fun _ => le_rfl⟩
  apply joined initStep count input (((size input count).mul (duration.add (const r 1))).add (const r 1))
  intro s k lt
  obtain ⟨B,hB⟩ := action s (k+1) (by omega)
  refine ⟨unaryLoop k B,?_⟩
  intro x σ src free
  exact repeat_spec lt (state x) (n x) (a*(r x+1)^d)
    (fun i hi => hB ⟨x,i,hi⟩) (n x) 0 (by omega) σ src free

theorem septenary (input : Fits r u) (count : Computes r u (digits n))
    (bound : Poly r (fun x => 7^(n x))) :
    Computes r u (digits fun x => 7^(n x)) := by
  let state := fun (_ : X) (i : ℕ) => ones (7^i)
  apply iterate (state := state) input (number input 1) count
  · let a := fun i : Range n => 7^i.2.val
    let R := fun i : Range n => r i.1
    have f : Fits R (digits a) := fit.mpr ((bound.restrict (fun i : Range n => i.1)).mono
      (fun i => Nat.pow_le_pow_right (by decide : 0 < 7) i.2.isLt.le))
    apply (times f (identity R (digits a)) (number f 7)).output
    intro i
    exact congrArg ones (pow_succ 7 i.2.val).symm

end OwfCommit.WordAlgorithmLoop
