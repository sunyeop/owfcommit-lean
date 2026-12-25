import V19DeviceProofCost
import V19DeviceProofUniform
import V19AdaptiveProofTrial
import V19TargetProofEnvelope

/-! Coherently expose any computable one-bit test of the estimated label.
The compiled instrument preserves the full outcome-indexed action. -/
namespace OwfCommit.V19GaugeProof

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (const)
open V19TargetProofSchedule (Num)
open V19TargetProofEnvelope (polynomial)
open V19GuessProofCompile (Device Emits)
open V19DeviceProof (bits_poly budget_poly enough program program_serves exact_program)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves)
open V19MotionProof (label)
open V19HeavySourceEstimate (estimator)
open V19AdaptiveProofTrial (Built Tagged)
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
    ∃ A : ∀ i, V19AdaptiveProofTrial.Device (p i) 1, Built r u A ∧
      ∀ i, ∃ B, Same B (estimator (D i).dilation (pairs i)) ∧
        Tagged (A i) rfl B (fun y _ => test i y) := by
  obtain ⟨m,M,hm⟩ := polynomial id input R ((bits_poly input E).add (const r 4))
  obtain ⟨k,K,hk⟩ := polynomial id input R (budget_poly input P M E)
  have ok : ∀ i, (D i).word.bits + 4 ≤ m i := hm
  have time : ∀ i, V19DeviceProof.budget (D i) (m i) ≤ k i := hk
  let B := fun i => (program (D i) (ok i) (time i) (pairs i)).plan
  let code := fun i (y : Option (Fin (2*(pairs i+1)+1))) (_ : Fin 1) => test i y
  have serves : Serves r u B (fun i => estimateTicks (pairs i))
      (fun i y => List.ofFn (code i y)) := by
    have h := compute B (program_serves ok time input P M K N E)
    simpa only [estimateTicks_eq,code,List.ofFn_succ,List.ofFn_zero] using h
  have small (i) : 1 ≤ k i := (by decide : 1 ≤ 2).trans (enough (D i) (time i)).2.2.2.2
  obtain ⟨A,built,tag⟩ := V19AdaptiveProofTrial.compile B code input R P M K
    (estimate_time input N) (number input 1) small
    (fun i => (program (D i) (ok i) (time i) (pairs i)).bound) serves
  refine ⟨A,built,fun i => ?_⟩
  have exactness := exact_program (D i) (ok i) (time i) (pairs i)
  exact ⟨_,V19AdaptiveProofTrial.same (B i) _ _ exactness,tag i rfl _ exactness⟩

end
end OwfCommit.V19GaugeProof
