import OwfCommit.Hashing.TargetReduction.Schedule
import OwfCommit.Recording.ResponseSampler.Data

/-! A short auxiliary argument preserves the public scale. Numeric outputs computed on these arguments admit a single computable bound on the original input. -/
namespace OwfCommit.TargetReductionEnvelope

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmSlice (joinWords joinBound)
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} {r L : X → ℕ} {u : X → Word}
    {v : Y → Word} {b : Y → ℕ} (f : Y → X)

theorem polynomial (H : Fits r u) (R : Num r u r)
    (P : Poly (r ∘ f) b) : ∃ B : X → ℕ, Num r u B ∧ ∀ y, b y ≤ B (f y) := by
  obtain ⟨c,e,le⟩ := P
  exact ⟨_,times H (number H c) (WordAlgorithmMul.power H (plus H R (number H 1)) e),le⟩

theorem bound (H : Fits r u) (R : Num r u r)
    (V : Fits (r ∘ f) v) (A : Num (r ∘ f) v b) :
    ∃ B : X → ℕ, Num r u B ∧ ∀ y, b y ≤ B (f y) :=
  polynomial f H R (size V A)

theorem extend (w : Y → Word) (H : Fits r u) (_R : Num r u r)
    (M : Num r u L) (h : ∀ y, (w y).length ≤ L (f y)) :
    ∃ v : Y → Word, Fits (r ∘ f) v ∧ Computes (r ∘ f) v w ∧ Access r u (r ∘ f) v f ∧
      ∀ {Z : Type} {s : Z → ℕ} {t : Z → Word} (p : Z → Y),
        Access r u s t (f ∘ p) → Computes s t (w ∘ p) → Access (r ∘ f) v s t p := by
  have W : Fits (r ∘ f) w := ((size H M).restrict f).mono h
  let v := fun y => joinWords (u (f y)) (w y)
  have D : Fits (r ∘ f) v := joinBound (H.restrict f) W
  obtain ⟨old,new⟩ := WordAlgorithmSlice.split (u := u ∘ f) (v := w) D
  refine ⟨v,D,new,⟨D,self _,old⟩,?_⟩
  intro Z s t p A B
  exact ⟨A.fit,A.scale,WordAlgorithmSlice.join A.fit A.read B⟩

end
end OwfCommit.TargetReductionEnvelope
