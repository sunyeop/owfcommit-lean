import OwfCommit.Circuits.PrivateRegisters.Round
import OwfCommit.Circuits.Frontier.Views

/-!
# Comparing idle devices at different dimensions

A private register may move into the reference without changing any
entry of the observed interaction, provided both devices decline every
request. No positivity, product state or blank-log assumption is used.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction SequentialVerifier HamiltonianProtocol SequentialSoundness
open FrontierCircuit (Device)
open TranscriptBridge (Update real programs observed observed_round)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 2600

private theorem sequence_blocks {k d e r t m : ℕ} {a b : Fin d × Fin r} {x y : Fin e × Fin t}
    (A : Fin k → Private (d*m)) (B : Fin k → Private (e*m))
    (h : ∀ i (σ : JointOperator (d*m) r) (τ : JointOperator (e*m) t),
      SameBlock a b x y σ τ → SameBlock a b x y ((A i).branch () σ) ((B i).branch () τ))
    {σ : JointOperator (d*m) r} {τ : JointOperator (e*m) t} (same : SameBlock a b x y σ τ) :
    SameBlock a b x y
      ((SequentialVerifier.sequence (List.ofFn A)).branch () σ)
      ((SequentialVerifier.sequence (List.ofFn B)).branch () τ) := by
  induction k generalizing σ τ with
  | zero =>
    simp only [List.ofFn_zero,SequentialVerifier.sequence,identity_branch]
    exact same
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,SequentialVerifier.sequence,SequentialVerifier.sequence,
      thenDo_branch,thenDo_branch]
    exact ih (fun i => A i.succ) (fun i => B i.succ) (fun i => h i.succ) (h 0 _ _ same)

variable (D E : Device) (P : BitProtocol) (n h : ℕ) (G : Graph h) (C : Cycle h)
  (d e : ℕ) (hd : Stops D.denote d) (he : Stops E.denote e) {m : ℕ} (δ : Update m)
  {r t : ℕ} {a b : Fin d × Fin r} {x y : Fin e × Fin t}
  {σ : JointOperator (d*m) r} {τ : JointOperator (e*m) t}
include hd he

theorem round (i : Fin (logSquaredRounds n)) (same : SameBlock a b x y σ τ) :
    SameBlock a b x y
      ((SampledHonest.realRound (programs Device.programs) (observed Device.programs D d δ)
        P n h G C (d*m) i).branch () σ)
      ((SampledHonest.realRound (programs Device.programs) (observed Device.programs E e δ)
        P n h G C (e*m) i).branch () τ) := by
  unfold SampledHonest.realRound
  rw [observed_round,observed_round]
  split
  · rename_i ok
    exact sampled hd he δ P G i C ok.1 ok.2 same
  · rw [identity_branch,identity_branch]
    exact same

theorem repeated (same : SameBlock a b x y σ τ) :
    SameBlock a b x y
      ((real (programs Device.programs) (observed Device.programs D d δ)
        P n h G C (d*m)).branch () σ)
      ((real (programs Device.programs) (observed Device.programs E e δ)
        P n h G C (e*m)).branch () τ) :=
  sequence_blocks _ _ (fun i _ _ ok => round D E P n h G C d e hd he δ i ok) same

end
end OwfCommit.PrivateDimension
