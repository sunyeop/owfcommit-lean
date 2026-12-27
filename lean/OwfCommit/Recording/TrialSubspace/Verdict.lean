import OwfCommit.Recording.EstimatorCircuit.Cost
import OwfCommit.Recording.EstimatorCircuit.Uniform
import OwfCommit.Circuits.AdaptiveTrials.Trial
import OwfCommit.Hashing.TargetReduction.Envelope

/-! Coherently expose any computable one-bit test of the estimated label.
The compiled instrument preserves the full outcome-indexed action. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (const)
open TargetReductionSchedule (Num)
open TargetReductionEnvelope (polynomial)
open GuessCircuitCompile (Device Emits)
open EstimatorCircuit (bits_poly budget_poly enough program program_serves exact_program)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves)
open RepairOperation (label)
open HeavySourceEstimate (estimator)
open AdaptiveTrial (Built Tagged)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p pairs : X → ℕ} {u : X → Word}

theorem verdict (D : ∀ i, Device (2^p i)) (E : Emits r u D)
    (input : Fits r u) (R : Num r u r) (P : Num r u p) (N : Num r u pairs)
    (test : ∀ i, Option (Fin (2*(pairs i+1)+1)) → Bool)
    (compute : ∀ {m k t : X → ℕ}
      (B : ∀ i, Plan (Option (Fin (2*(pairs i+1)+1))) (2^(p i + m i)) (k i)),
      Serves r u B t (fun _ => label) → Serves r u B t (fun i y => [test i y])) :
    ∃ A : ∀ i, AdaptiveTrial.Device (p i) 1, Built r u A ∧
      ∀ i, ∃ B, Same B (estimator (D i).dilation (pairs i)) ∧
        Tagged (A i) rfl B (fun y _ => test i y) := by
  obtain ⟨m,M,hm⟩ := polynomial id input R ((bits_poly input E).add (const r 4))
  obtain ⟨k,K,hk⟩ := polynomial id input R (budget_poly input P M E)
  have ok : ∀ i, (D i).word.bits + 4 ≤ m i := hm
  have time : ∀ i, EstimatorCircuit.budget (D i) (m i) ≤ k i := hk
  let B := fun i => (program (D i) (ok i) (time i) (pairs i)).plan
  let code := fun i (y : Option (Fin (2*(pairs i+1)+1))) (_ : Fin 1) => test i y
  have serves : Serves r u B (fun i => estimateTicks (pairs i))
      (fun i y => List.ofFn (code i y)) := by
    have h := compute B (program_serves ok time input P M K N E)
    simpa only [estimateTicks_eq,code,List.ofFn_succ,List.ofFn_zero] using h
  have small (i) : 1 ≤ k i := (by decide : 1 ≤ 2).trans (enough (D i) (time i)).2.2.2.2
  obtain ⟨A,built,tag⟩ := AdaptiveTrial.compile B code input R P M K
    (estimate_time input N) (number input 1) small
    (fun i => (program (D i) (ok i) (time i) (pairs i)).bound) serves
  refine ⟨A,built,fun i => ?_⟩
  have exactness := exact_program (D i) (ok i) (time i) (pairs i)
  exact ⟨_,AdaptiveTrial.same (B i) _ _ exactness,tag i rfl _ exactness⟩

end
end OwfCommit.TrialSubspace
