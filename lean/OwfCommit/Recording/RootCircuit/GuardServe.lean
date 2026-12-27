import OwfCommit.Recording.RootCircuit.Guard
import OwfCommit.Recording.ResponseSampler.Option

/-! The public mode guard decides between a bounded measured trial and
a constant abort without changing its allotted runtime. -/
namespace OwfCommit.RootCircuitGuard

open StackProgramCode WordAlgorithmCalc ResponseSamplerData
open TrialSubspace (Run)
open ResponseSamplerLocal (constant)
open ResponseSamplerOption (servesFlag)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {d k t r : X → ℕ} {u : X → Word} {β : X → Type}
  {enc : ∀ x, β x → Word}

theorem serves (test : X → Prop) [∀ x, Decidable (test x)] (abort : ∀ x, β x)
    (Q : ∀ x, Run (β x) (d x) (k x) (t x))
    (check : Computes r u (fun x => [decide (test x)]))
    (stop : Computes r u (fun x => enc x (abort x)))
    (active : Serves r u (fun x => (Q x).plan) t enc) :
    Serves r u (fun x => (gated (test x) (abort x) (Q x)).plan) t enc := by
  let z (x : X) : Option Unit := if test x then some () else none
  have pass : Computes r u (fun x => [(z x).isSome]) := by
    apply check.output
    intro x
    by_cases ok : test x <;> simp [z,ok]
  apply servesFlag (o := z) pass
  · intro Y s v a f H eq
    have good (y : Y) : test (a y) := by
      by_contra bad
      have h := eq y
      simp [z,bad] at h
    simp only [gated,ite_eq_left (good _)]
    exact active.pull H
  · intro Y s v a H eq
    have bad (y : Y) : ¬test (a y) := by
      intro good
      have h := eq y
      simp [z,good] at h
    simp only [gated,ite_eq_right (bad _)]
    exact ResponseSamplerCompose.fixed (H.get stop)

end
end OwfCommit.RootCircuitGuard
