import OwfCommit.Recording.Controller.RootKit
import OwfCommit.Hashing.TargetReduction.Verdict
import OwfCommit.Recording.TrialSubspace.Verdict

/-! Generate coherent verdict devices after binding the requested estimate. -/
namespace OwfCommit.RecorderControllerRootKit

open ClassicalInteraction TrialSubspace
open RecorderControllerRequest (Query Prefix Packed Fresh RootInput cost fuel)
open RecorderControllerProgram (Devices Generates Allocation)
open TrialSubspace.Emit (cellCode cellDecode cell_inverse cell_decoder)
open RootCircuitSlot (good)
open AdaptiveTrial (Tagged Built Device)
open GuessCircuitCompile (Emits)
open HeavySourceEstimate (estimator)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmRelease
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r L c m p n j g k : X → ℕ} {u : X → Word}
    {v : Query L c → Word} {w : Enquiry L c m → Word}
    (P : Packed r u v) (T : RootInput r u w)
    (D : ∀ y : Query L c, GuessCircuitCompile.Device (2^p y.x))
    (W : ∀ z : Enquiry L c m, Device (p z.q.x) (n z.q.x+1))

structure Verifies (B : Board L c m p n) : Prop where
  test : ∀ z : Enquiry L c m, ∃ I, Same I (estimator (B.guess z.q).dilation
    (UniformEstimateCutoff.pairs (m z.q.x))) ∧
    Tagged (B.test z) rfl I (fun x _ => Test (m z.q.x) z.y x)

include P T in
theorem generate (fit : Fits r u) (R : Num r u r) (M : Num r u m)
    (N : Num r u (fun x => UniformEstimateCutoff.pairs (m x)))
    (Q : Num r u p) (U : Num r u n)
    (issued : Emits (cost r) v D) (trial : Built (fuel r) w W) :
    ∃ E : ∀ z : Enquiry L c m, Device (p z.q.x) 1,
      Generates (⟨D,W,E⟩ : Board L c m p n) r u v w ∧
        Verifies (⟨D,W,E⟩ : Board L c m p n) := by
  have A := P.access Fresh.q T.branch
  have H := T.branch.base
  have emit : Emits (fuel r) w (fun z : Enquiry L c m => D z.q) :=
    ⟨A.get issued.1,A.get issued.2⟩
  obtain ⟨E,ready,ok⟩ := TrialSubspace.verdict
    (fun z : Enquiry L c m => D z.q) emit H.fit (H.get R) (H.get Q) (H.get N)
    (fun z => Test (m z.q.x) z.y)
    (fun _ S => TargetReductionVerdict.fresh (fun z : Enquiry L c m => z.y)
      H.fit (H.get N) (H.get M) T.value S)
  exact ⟨E,⟨Q,plus fit U (number fit 1),P.code.base,A,issued,trial,ready⟩,⟨ok⟩⟩

theorem verified {B : Board L c m p n} (V : Verifies B)
    (h : Allocation B j g k) (z : Enquiry L c m)
    (trial : Instrument (Option (Bits (n z.q.x))) (2^p z.q.x))
    (estimate : Unit → Instrument (Option (Fin (Clock (m z.q.x)))) (2^p z.q.x))
    (T : ∃ J, Same J trial ∧ Tagged (B.trial z) rfl J (cellCode (n z.q.x)))
    (S : Same (estimator (B.guess z.q).dilation (UniformEstimateCutoff.pairs (m z.q.x)))
      (estimate ())) :
    RootCircuitRead.RecordMatch trial estimate (Value (m z.q.x))
      (Threshold (m z.q.x)) (m z.q.x) z.y
      (TrialWireValid.start (p := p z.q.x) rfl (j z.q.x) (g z.q.x)) (repair h z) := by
  obtain ⟨I,H,A⟩ := V.test z
  exact correct h z trial estimate T ⟨I,fun E => (H E).trans (S E),A⟩

end
end OwfCommit.RecorderControllerRootKit
