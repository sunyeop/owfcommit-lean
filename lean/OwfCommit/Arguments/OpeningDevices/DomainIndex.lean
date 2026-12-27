import OwfCommit.Arguments.OpeningDevices.Cover

/-! Append the component, repetition and public target to each base input. -/
namespace OwfCommit.OpeningDeviceDomainIndex

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open TargetReductionEnvelope (extend)
open RecorderControllerBudget (Budget)
open OpeningDevice (cover cover_budget)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r c j w : X → ℕ} {u : X → Word}

structure Index (c j w : X → ℕ) where
  x : X
  component : Fin (c x)
  repetition : Fin (j x)
  target : Bits (w x)

abbrev scale (r : X → ℕ) (y : Index c j w) := r y.x

structure Packed (r : X → ℕ) (u : X → Word) (v : Index c j w → Word) : Prop where
  base : Access r u (scale r) v Index.x
  component : Num (scale r) v (fun y => y.component.val)
  repetition : Num (scale r) v (fun y => y.repetition.val)
  target : Computes (scale r) v (fun y => List.ofFn y.target)
  access : ∀ {Y : Type} {s : Y → ℕ} {a : Y → Word} (p : Y → Index c j w),
    Access r u s a (fun i => (p i).x) →
    Num s a (fun i => (p i).component.val) →
    Num s a (fun i => (p i).repetition.val) →
    Computes s a (fun i => List.ofFn (p i).target) →
    Access (scale r) v s a p

theorem pack (H : Fits r u) (R : Num r u r) (C : Num r u c) (J : Num r u j)
    (W : Num r u w) : ∃ v : Index c j w → Word, Packed r u v := by
  let f : Index c j w → X := Index.x
  obtain ⟨v₁,h₁,N,A₁,b₁⟩ := extend f (digits fun z => z.component.val) H R C (by
    intro z
    simp only [digits,StackProgramUnary.ones,List.length_replicate]
    exact z.component.isLt.le)
  obtain ⟨v₂,h₂,B,A₂,b₂⟩ := extend id (digits fun z : Index c j w => z.repetition.val)
    h₁ (A₁.get R) (A₁.get J) (by
      intro z
      simp only [digits,StackProgramUnary.ones,List.length_replicate]
      exact z.repetition.isLt.le)
  have A := A₁.trans A₂
  obtain ⟨v₃,_,T,A₃,b₃⟩ := extend id (fun z : Index c j w => List.ofFn z.target)
    h₂ (A.get R) (A.get W) (by intro z; rw [List.length_ofFn]; exact le_rfl)
  refine ⟨v₃,⟨A.trans A₃,A₃.get (A₂.get N),A₃.get B,T,?_⟩⟩
  intro Y s a p U V E F
  exact b₃ p (b₂ p (b₁ p U V) E) F

end
end OwfCommit.OpeningDeviceDomainIndex
