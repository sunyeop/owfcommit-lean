import V19RoutineProofInvoke

/-! Combine two computed stacks and reclaim the second one. Specialize to unary numbers. -/
namespace OwfCommit.V19RoutineProofJoin

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofLower
open V19StackProofRoute
open V19RoutineProofFinite V19RoutineProofGrowth
open V19RoutineProofCalc V19RoutineProofMove V19StackProofCompose
open V19RoutineProofSave V19RoutineProofFlush V19StackProofEmbed
open V19RoutineProofInvoke
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a b c : X → ℕ} {u v w z : X → Word}

def Join (u v w : X → Word) (t : X → ℕ) : Prop :=
  ∀ s k : ℕ, s < k → ∃ B : Proc, ∀ x σ, σ s = u x → Vacant σ k →
    Runs B (wr σ k (v x)) (wr σ s (w x)) [] (t x)

theorem joined {t : X → ℕ} (left : Computes r u v) (right : Computes r u w)
    (input : Fits r u) (p : Poly r t) (body : Join v w z t) : Computes r u z := by
  obtain ⟨tf,pf,hf⟩ := left
  obtain ⟨tg,pg,hg⟩ := right
  have d := ((const r 5).mul input).add (const r 2)
  refine ⟨_,((d.add pf).add pg).add p,?_⟩
  intro s k lt
  obtain ⟨F,rF⟩ := hf s (k+1) (by omega)
  obtain ⟨G,rG⟩ := hg k (k+1) (by omega)
  obtain ⟨B,rB⟩ := body s k lt
  refine ⟨((duplicate s (k+1) k ▷ₛ F) ▷ₛ G) ▷ₛ B,?_⟩
  intro x σ src free
  have prep := duplicate_run (by omega : s ≠ k+1) (ne_of_lt lt) (by omega : k+1 ≠ k)
    src (free _ (by omega))
  rw [free k le_rfl,List.append_nil] at prep
  have fst := prep.thenDo (rF x _ (by simp [ne_of_lt lt,src]) (free.push _))
  rw [wr_comm _ (ne_of_gt lt)] at fst
  have fs := free.write lt (v x)
  have snd := fst.thenDo (rG x _ (wr_self ..) (fs.push _))
  rw [wr_twice] at snd
  have go := snd.thenDo (rB x _ (wr_self ..) fs)
  rw [wr_twice] at go
  exact go

abbrev digits (a : X → ℕ) : X → Word := fun x => ones (a x)

@[simp] theorem digits_length (a : X → ℕ) (x : X) : (digits a x).length = a x := by
  simp [digits,ones]

theorem fit {a : X → ℕ} : Fits r (digits a) ↔ Poly r a := by
  simp [Fits]

theorem size (input : Fits r u) (run : Computes r u (digits a)) : Poly r a :=
  fit.mp (fits_of_computes run input)

theorem plus (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Computes r u (digits fun x => a x+b x) :=
  (V19RoutineProofRelease.append A B input (fits_of_computes A input)).output fun _ => (ones_add ..).symm

theorem number (input : Fits r u) (n : ℕ) : Computes r u (digits fun _ => n) :=
  V19RoutineProofRelease.literal input (ones n)

end OwfCommit.V19RoutineProofJoin
