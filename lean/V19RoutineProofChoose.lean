import V19RoutineProofSub

/-! Only the chosen branch has to run within the budget. Restrict the domains accordingly. -/
namespace OwfCommit.V19RoutineProofChoose

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofLower
open V19StackProofRoute
open V19RoutineProofFinite V19RoutineProofGrowth
open V19RoutineProofCalc V19RoutineProofMove V19StackProofCompose
open V19RoutineProofSave V19RoutineProofFlush V19StackProofEmbed
open V19RoutineProofInvoke
open V19RoutineProofJoin
open V19RoutineProofSub
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a : X → ℕ} {u v : X → Word}

theorem clock (c : Computes r u v) :
    ∃ b k : ℕ, Action u v (fun x => b*(r x+1)^k) := by
  obtain ⟨t,⟨b,k,p⟩,go⟩ := c
  refine ⟨b,k,?_⟩
  intro s j lt
  obtain ⟨B,h⟩ := go s j lt
  exact ⟨B,fun x σ src free => (h x σ src free).weaken (p x)⟩

def On (r : X → ℕ) (u v : X → Word) (P : X → Prop) : Prop :=
  Computes (fun x : Subtype P => r x.val) (fun x => u x.val) (fun x => v x.val)

theorem choose (input : Fits r u) (cond : Computes r u (digits a))
    (yes : On r u v (fun x => 0 < a x)) (no : On r u v (fun x => a x = 0)) :
    Computes r u v := by
  have p := size input cond
  obtain ⟨ta,pa,c⟩ := cond
  obtain ⟨j,e,hj⟩ := clock yes
  obtain ⟨l,f,hl⟩ := clock no
  have first := (((const r 5).mul input).add (const r 2)).add pa
  have last := ((((const r 2).mul p).add (const r 2)).add
    (show Poly r (fun x => j*(r x+1)^e) from ⟨j,e,fun _ => le_rfl⟩)).add
    (show Poly r (fun x => l*(r x+1)^f) from ⟨l,f,fun _ => le_rfl⟩)

  refine ⟨_,first.add last,?_⟩
  intro s k lt
  obtain ⟨C,cl⟩ := c k (k+1) (by omega)
  obtain ⟨Y,yl⟩ := hj s k lt
  obtain ⟨N,nl⟩ := hl s k lt
  let branchCode := test k N N (clear k ▷ₛ Y)
  refine ⟨(duplicate s (k+1) k ▷ₛ C) ▷ₛ branchCode,?_⟩
  intro x σ src free
  have prep := duplicate_run (by omega : s ≠ k+1) (ne_of_lt lt) (by omega : k+1 ≠ k)
    src (free _ (by omega))
  rw [free k le_rfl,List.append_nil] at prep
  have start := prep.thenDo (cl x _ (wr_self ..) (free.push _))
  rw [wr_twice] at start
  have select : Runs branchCode (wr σ k (digits a x)) (wr σ s (v x)) []
      (2*a x+2+j*(r x+1)^e+l*(r x+1)^f) := by
    unfold digits
    cases h : a x with
    | zero =>
      change Runs branchCode (wr σ k []) _ _ _
      rw [same_empty (free k le_rfl)]
      have done : Runs branchCode σ (wr σ s (v x)) [] (l*(r x+1)^f+1) := by
        apply branch_empty (free k le_rfl)
        exact nl ⟨x,h⟩ σ src free
      exact done.weaken (by omega)
    | succ m =>
      have erase := V19StackProofUnary.erase (σ := wr σ k (ones m)) (s := k) (n := m) (wr_self ..)
      rw [wr_twice,same_empty (free k le_rfl)] at erase
      have done : Runs branchCode (wr σ k (ones (m+1))) (wr σ s (v x)) []
          (2*m+1+j*(r x+1)^e+1) := by
        apply branch_pop (b := true) (a := ones m)
        · rw [wr_self,cons_ones]
        · change Runs (clear k ▷ₛ Y) (wr (wr σ k (ones (m+1))) k (ones m)) _ _ _
          rw [wr_twice]
          exact erase.thenDo (yl ⟨x,by omega⟩ σ src free)
      exact done.weaken (by omega)
  exact start.thenDo select

end OwfCommit.V19RoutineProofChoose
