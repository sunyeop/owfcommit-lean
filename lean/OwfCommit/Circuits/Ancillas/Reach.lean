import OwfCommit.Circuits.Ancillas.ReachRound
import OwfCommit.Circuits.Ancillas.Correspondence
import OwfCommit.Circuits.Ancillas.Watch

/-!
# Reverse simulation on reachable interactions

A sender bound at the current parameter and a packet budget for the
current round suffice. The equality with a log holds on arbitrary input
operators, even when the private, log and reference registers are
correlated. Removing a one-value log gives the unobserved equality.
-/
namespace OwfCommit.FreshAncilla

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol VerifiedSimulation
open CircuitModel (SameChannel)
open FrontierCircuit (Device)
open AdaptiveVerifier (limit)
open RoundScheduleTraffic (Guard)
open HonestImplementationTiming (Protocol)
open TranscriptBridge (Update observed observed_round observed_real attach forget real)
open TranscriptBridge.Terminal.Reach (budget)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 3200

section

variable (D : Device) (c k : ℕ) (P : BitProtocol) (J : Round) (E : Protocol P) (u : ℕ)
  (guard : Guard P J.n u)
  (le : budget (D.denote.retime J.size) J E u ≤ limit c k J.size)
include guard le

theorem backward_watch_round (C : Cycle J.h) {m : ℕ} (δ : Update m) :
    SameChannel
      (SampledHonest.realRound (TranscriptBridge.programs Device.programs)
        (observed Device.programs D J.d δ) P J.n J.h J.graph C (J.d*m) J.i)
      (SampledHonest.realRound (TranscriptBridge.programs programs)
        (observed programs (ofDevice D c k) J.d δ) P J.n J.h J.graph C (J.d*m) J.i) := by
  have fresh : SameChannel
      (SampledHonest.realRound (TranscriptBridge.programs programs)
        (observed programs (ofDevice D c k) J.d δ) P J.n J.h J.graph C (J.d*m) J.i)
      (SampledHonest.realRound (TranscriptBridge.programs CircuitAlphabet.programs)
        (observed CircuitAlphabet.programs (restrict D c k).denote J.d δ)
          P J.n J.h J.graph C (J.d*m) J.i) :=
    CircuitContinuation.Watch.realRound (ofGuarded_matches (restrict D c k)) δ P J C
  intro r ρ
  refine Eq.trans ?_ (fresh ρ).symm
  apply congrArg (fun I : Instrument Unit (J.d*m) => I.branch () ρ)
  unfold SampledHonest.realRound
  rw [observed_round,observed_round]
  split
  · rename_i valid
    change ((TranscriptBridge.watch δ (D.denote.verifier P J)).replies J.graph).sampledHonestInstrument
      J.graph C valid.1 valid.2 = _
    rw [← D.network_eq] at le ⊢
    exact Reach.sampled (restrict D c k) J E guard le δ C valid.1 valid.2
  · rfl

theorem backward_round (C : Cycle J.h) :
    SameChannel
      (SampledHonest.realRound Device.programs D P J.n J.h J.graph C J.d J.i)
      (SampledHonest.realRound programs (ofDevice D c k) P J.n J.h J.graph C J.d J.i) := by
  intro r ρ
  by_cases h : IsCycle C ∧ Contains J.graph C
  · let δ : Update 1 := fun _ => id
    let σ := attach (0 : Fin 1) ρ
    have eq := backward_watch_round D c k P J E u guard le C δ σ
    have a := (observed_real Device.programs D J.d δ P J.n J.h J.graph C J.i h.1 h.2 σ).1
    have b := (observed_real programs (ofDevice D c k) J.d δ P J.n J.h J.graph C J.i h.1 h.2 σ).1
    have back : forget σ = ρ := TranscriptBridge.forget_attach _ _
    rw [back] at a b
    exact a.symm.trans ((congrArg (fun x : JointOperator (J.d*1) r => forget (m := 1) x) eq).trans b)
  · simp only [SampledHonest.realRound,dite_eq_right h]

end

variable (D : Device) (c k : ℕ) (P : BitProtocol) (n h : ℕ) (G : Graph h) (C : Cycle h)
  (d : ℕ) (E : Protocol P) (u : ℕ) (guard : Guard P n u)
  (le : ∀ i, let J : Round := ⟨n,h,G,d,i⟩
             budget (D.denote.retime J.size) J E u ≤ limit c k J.size)
include guard le

theorem backward_watch {m : ℕ} (δ : Update m) :
    SameChannel
      (real (TranscriptBridge.programs Device.programs)
        (observed Device.programs D d δ) P n h G C (d*m))
      (real (TranscriptBridge.programs programs)
        (observed programs (ofDevice D c k) d δ) P n h G C (d*m)) :=
  SameChannel.sequence _ _ fun i => backward_watch_round D c k P ⟨n,h,G,d,i⟩ E u guard (le i) C δ

theorem backward_repeated :
    SameChannel (real Device.programs D P n h G C d)
      (real programs (ofDevice D c k) P n h G C d) :=
  SameChannel.sequence _ _ fun i => backward_round D c k P ⟨n,h,G,d,i⟩ E u guard (le i) C

end
end OwfCommit.FreshAncilla
