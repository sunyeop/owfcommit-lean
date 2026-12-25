import V19GaugeProofVerdict
import V19TargetProofVerdict

/-! Compile the accept test for a variable public source score. The emitted
device preserves the full instrument, including its failed observation. -/
namespace OwfCommit.V19MeterProofVerdict

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19TargetProofSchedule (Num)
open V19GuessProofCompile (Device Emits)
open V19HeavySourceEstimate (estimator)
open V19GaugeProof (Same sourceAccept)
open V19AdaptiveProofTrial (Built Tagged)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p pairs fuel : X → ℕ} {u : X → Word}

theorem verdict (D : ∀ i, Device (2^p i)) (E : Emits r u D)
    (H : Fits r u) (R : Num r u r) (P : Num r u p) (N : Num r u pairs)
    (F : Num r u fuel) (y : ∀ i, Fin (2*(pairs i+1)+1)) (Y : Num r u (fun i => (y i).val)) :
    ∃ A : ∀ i, V19AdaptiveProofTrial.Device (p i) 1, Built r u A ∧
      ∀ i, ∃ B, Same B (estimator (D i).dilation (pairs i)) ∧
        Tagged (A i) rfl B (fun z _ => sourceAccept (pairs i) (fuel i) (y i) z) :=
  V19GaugeProof.verdict D E H R P N (fun i => sourceAccept (pairs i) (fuel i) (y i))
    (fun _ h => V19TargetProofVerdict.source y H N F Y h)

end
end OwfCommit.V19MeterProofVerdict
