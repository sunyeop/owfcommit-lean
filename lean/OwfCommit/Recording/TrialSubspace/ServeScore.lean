import OwfCommit.Recording.TrialSubspace.ServeAlternate
import OwfCommit.Recording.TrialSubspace.ServeCount

/-! Uniformly run and score both three-step tests, then clear and reset
the workspace. All time bounds refer to the public pair count. -/
namespace OwfCommit.TrialSubspace

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose WordAlgorithmSub
open WordAlgorithmBit (readBit)
open ResponseSamplerData (Serves)
open ResponseSamplerCompose (transform)
open RepairOperation (label)
open scoped Classical

noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r d k n : X → ℕ} {u : X → Word}
    {P Q : ∀ x, Run Bool (d x) (k x) 3}

theorem scored_serves (fit : Fits r u) (K : Computes r u (digits k))
    (N : Computes r u (digits n))
    (A : Serves r u (fun x => (P x).plan) (fun _ => 3) bitCode)
    (B : Serves r u (fun x => (Q x).plan) (fun _ => 3) bitCode) :
    Serves r u (fun x => (scored (P x) (Q x) (n x)).plan)
      (fun x => scoredTicks 3 (n x)) (fun _ h => List.ofFn h) := by
  have M := plus fit N (number fit 1)
  have L := times fit (number fit 2) M
  let last := fun x => (⟨2*(n x+1)-1,by omega⟩ : Fin (2*(n x+1)))
  have I : Computes r u (digits fun x => (last x).val) := minus fit L (number fit 1)
  apply seq_serves (m := fun x => cleanupTicks 3 (n x + 1))
    (fun x h => changeLabel (clear (P x) (Q x) (n x+1) (h (last x))) fun _ => h)
    (Alternate.alternating_serves fit K A B M) K (alternate_time fit L)
  intro Y s v a h H val
  have bit := readBit (v := h) (i := fun y => last (a y)) H.fit val (H.get I)
  have tail := clear_serves H.fit (H.get K) (A.pull H) (B.pull H) (H.get M) bit
  exact transform (fun y _ => h y) tail (fun _ _ D _ => D.get val)

theorem estimate_serves {F : ∀ x, Run Unit (d x) (k x) 1}
    {D : ∀ x, Run Unit (d x) (k x) 6}
    (fit : Fits r u) (K : Computes r u (digits k)) (N : Computes r u (digits n))
    (prep : Serves r u (fun x => (F x).plan) (fun _ => 1) unitCode)
    (A : Serves r u (fun x => (P x).plan) (fun _ => 3) bitCode)
    (B : Serves r u (fun x => (Q x).plan) (fun _ => 3) bitCode)
    (reset : Serves r u (fun x => (D x).plan) (fun _ => 6) unitCode) :
    Serves r u (fun x => (estimate (F x) (P x) (Q x) (D x) (n x)).plan)
      (fun x => estimateTicks (n x)) (fun _ => label) := by
  have full := packed_serves K (number fit 1) (scored_time fit N) prep
    (scored_serves fit K N A B) reset
  exact transform (fun x => count (n x)) full
    (fun _ h H val => count_label (h := h) H.fit (H.get N) val)

variable {p q : X → ℕ} {e₀ : ∀ x, Fin (2^p x) ↪ Fin (2^q x)}
    {F₁ R₁ F₂ R₂ W : ∀ x, Run Unit (2^q x) (k x) 1}
    {M₁ M₂ : ∀ x, Run Bool (2^q x) (k x) 1}

theorem planned_with_decoder (hp : ∀ x, p x ≤ k x) (hq : ∀ x, q x ≤ k x)
    (fit : Fits r u) (K : Computes r u (digits k)) (N : Computes r u (digits n))
    (f₁ : Serves r u (fun x => (F₁ x).plan) (fun _ => 1) unitCode)
    (r₁ : Serves r u (fun x => (R₁ x).plan) (fun _ => 1) unitCode)
    (f₂ : Serves r u (fun x => (F₂ x).plan) (fun _ => 1) unitCode)
    (r₂ : Serves r u (fun x => (R₂ x).plan) (fun _ => 1) unitCode)
    (m₁ : Serves r u (fun x => (M₁ x).plan) (fun _ => 1) bitCode)
    (m₂ : Serves r u (fun x => (M₂ x).plan) (fun _ => 1) bitCode)
    (reset : Serves r u
      (fun x => (decoder (e₀ x) (hp x) (hq x) (R₂ x) (M₂ x) (W x)).plan)
      (fun _ => 6) unitCode) :
    Serves r u (fun x => (planned (e₀ x) (hp x) (hq x) (F₁ x) (R₁ x) (F₂ x)
      (R₂ x) (M₁ x) (M₂ x) (W x) (n x)).plan)
      (fun x => estimateTicks (n x)) (fun _ => label) :=
  estimate_serves fit K N f₂
    (packed_serves K (number fit 1) (number fit 1) f₁ m₁ r₁)
    (packed_serves K (number fit 1) (number fit 1) r₂ m₂ f₂) reset

end
end OwfCommit.TrialSubspace
