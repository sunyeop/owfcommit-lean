import OwfCommit.Recording.TrialSubspace.ServePort
import OwfCommit.Recording.TrialSubspace.ServeScore
import OwfCommit.Recording.EstimatorCircuit.Decoder

/-! Uniform controller for the complete seven-gate estimate, including
the restart on an unsuccessful return test. -/
namespace OwfCommit.TrialSubspace

open StackProgramCode StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose
open WordAlgorithmSum (numEq)
open ResponseSamplerData (Serves)
open RepairOperation (label)
open TrialSubspace.Emit (Decoder)
open FiniteGateSet (basis)
open scoped Classical

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n k : X → ℕ} {u : X → Word}

theorem operation_time (fit : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => 9 + 6 * n x) :=
  numEq (cycle_time fit N) (fun _ => duration_eq _)

variable {p q : X → ℕ} {e₀ : ∀ x, Fin (2^p x) ↪ Fin (2^q x)}
    {F₁ R₁ F₂ R₂ W : ∀ x, Run Unit (2^q x) (k x) 1}
    {M₁ M₂ : ∀ x, Run Bool (2^q x) (k x) 1}

theorem planned_serves (hp : ∀ x, p x ≤ k x) (hq : ∀ x, q x ≤ k x)
    (fit : Fits r u) (P : Computes r u (digits p)) (Q : Computes r u (digits q))
    (K : Computes r u (digits k)) (N : Computes r u (digits n))
    (E : Decoder r u (fun x v => (basis (q x)).symm (e₀ x (basis (p x) v)))
      (fun _ b => List.ofFn b))
    (f₁ : Serves r u (fun x => (F₁ x).plan) (fun _ => 1) unitCode)
    (r₁ : Serves r u (fun x => (R₁ x).plan) (fun _ => 1) unitCode)
    (f₂ : Serves r u (fun x => (F₂ x).plan) (fun _ => 1) unitCode)
    (r₂ : Serves r u (fun x => (R₂ x).plan) (fun _ => 1) unitCode)
    (m₁ : Serves r u (fun x => (M₁ x).plan) (fun _ => 1) bitCode)
    (m₂ : Serves r u (fun x => (M₂ x).plan) (fun _ => 1) bitCode)
    (w : Serves r u (fun x => (W x).plan) (fun _ => 1) unitCode) :
    Serves r u (fun x => (planned (e₀ x) (hp x) (hq x) (F₁ x) (R₁ x) (F₂ x)
      (R₂ x) (M₁ x) (M₂ x) (W x) (n x)).plan)
      (fun x => 12 * (n x+1) + 7) (fun _ => label) := by
  have cleanup := decoder_serves hp hq fit P Q K E r₂ m₂ w
  have law := planned_with_decoder hp hq fit K N f₁ r₁ f₂ r₂ m₁ m₂ cleanup
  simpa only [estimateTicks_eq] using law

end
end OwfCommit.TrialSubspace
