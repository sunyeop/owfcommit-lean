import V19RoutineProofRelease

/-! Bound every stack by accounting for single-step pushes. Clear any finite stack list. -/
namespace OwfCommit.V19RoutineProofFlush

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofLower
open V19StackProofRoute
open V19RoutineProofFinite V19RoutineProofGrowth
open V19RoutineProofCalc V19RoutineProofMove V19StackProofCompose
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {S T : Type} [DecidableEq S]

theorem one_step (op : Op S T) (σ : Bank S) (i : S) :
    ((op.act σ).2.1 i).length ≤ (σ i).length+1 := by
  cases op with
  | put s b j =>
    by_cases e : i = s <;> simp [Op.act,e]
  | read s next =>
    simp only [Op.act]
    cases a : σ s with
    | nil => simp
    | cons b w =>
      by_cases e : i = s
      · simp [e,a]; omega
      · simp [e]
  | _ => simp [Op.act]

theorem growth {B : Block S} {pc : Option B.PC} {σ τ : Bank S} {w : Word} {k : ℕ}
    (p : Path B pc σ τ w k) (i : S) : (τ i).length ≤ (σ i).length+k := by
  induction p with
  | done => exact le_rfl
  | @more j l σ τ υ bits out n head tail ih =>
    have len := one_step (B.table j) σ i
    rw [head] at len
    dsimp only at len
    omega

theorem stack_le {B : Block S} {σ τ : Bank S} {w : Word} {k : ℕ}
    (p : Runs B σ τ w k) (i : S) : (τ i).length ≤ (σ i).length+k := by
  obtain ⟨n,le,r⟩ := p
  exact (growth r i).trans (Nat.add_le_add_left le _)

theorem fits_of_computes {X : Type} {u v : X → Word} {r : X → ℕ}
    (a : Computes r u v) (h : Fits r u) : Fits r v := by
  obtain ⟨t,p,c⟩ := a
  obtain ⟨B,b⟩ := c 0 1 (by decide)
  apply (Poly.add h p).mono
  intro x
  have src : init (0 : ℕ) (u x) 0 = u x := by simp [init]
  have free : Vacant (init 0 (u x)) 1 := by
    intro i hi
    simp [init,show i ≠ 0 by omega]
  have le := stack_le (b x _ src free) 0
  rwa [src,wr_self] at le

def flush : List S → Block S
  | [] => idle S
  | s :: rest => remove s ▷ₛ flush rest

theorem flush_run {σ τ : Bank S} {length : ℕ} (ss : List S)
    (h : ∀ i ∈ ss, (σ i).length ≤ length) (empty : ∀ i ∈ ss, τ i = [])
    (same : ∀ i ∉ ss, σ i = τ i) :
    Runs (flush ss) σ τ [] (ss.length*(2*length+1)+1) := by
  induction ss generalizing σ with
  | nil =>
    have eq : σ = τ := by funext i; exact same i (by simp)
    rw [eq,List.length_nil,Nat.zero_mul]
    exact idle_run _
  | cons s ss ih =>
    have go := remove_run (s := s) (σ := σ) rfl
    have tail := ih (σ := wr σ s []) (by
      intro i hi
      by_cases e : i = s
      · simp [e]
      · rw [wr_other _ _ e]
        exact h i (List.mem_cons_of_mem s hi))
      (fun i hi => empty i (List.mem_cons_of_mem s hi)) (by
        intro i hi
        by_cases e : i = s
        · rw [e,wr_self,empty _ (by simp)]
        · rw [wr_other _ _ e,same _ (by simp [hi,e])])
    apply (go.thenDo tail).weaken
    rw [List.length_cons,Nat.succ_mul ss.length]
    have := h s List.mem_cons_self
    omega

end OwfCommit.V19RoutineProofFlush
