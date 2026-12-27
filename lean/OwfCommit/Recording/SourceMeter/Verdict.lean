import OwfCommit.Recording.TrialSubspace.Verdict
import OwfCommit.Hashing.TargetReduction.Verdict

/-! Compile the accept test for a variable public source score. The emitted
device preserves the full instrument, including its failed observation. -/
namespace OwfCommit.SourceMeterVerdict

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open TargetReductionSchedule (Num)
open GuessCircuitCompile (Device Emits)
open HeavySourceEstimate (estimator)
open TrialSubspace (Same sourceAccept)
open AdaptiveTrial (Built Tagged)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p pairs fuel : X → ℕ} {u : X → Word}

theorem verdict (D : ∀ i, Device (2^p i)) (E : Emits r u D)
    (H : Fits r u) (R : Num r u r) (P : Num r u p) (N : Num r u pairs)
    (F : Num r u fuel) (y : ∀ i, Fin (2*(pairs i+1)+1)) (Y : Num r u (fun i => (y i).val)) :
    ∃ A : ∀ i, AdaptiveTrial.Device (p i) 1, Built r u A ∧
      ∀ i, ∃ B, Same B (estimator (D i).dilation (pairs i)) ∧
        Tagged (A i) rfl B (fun z _ => sourceAccept (pairs i) (fuel i) (y i) z) :=
  TrialSubspace.verdict D E H R P N (fun i => sourceAccept (pairs i) (fuel i) (y i))
    (fun _ h => TargetReductionVerdict.source y H N F Y h)

end
end OwfCommit.SourceMeterVerdict
