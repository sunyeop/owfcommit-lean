import V19RecordProofRootKit
import V19TargetProofVerdict
import V19GaugeProofVerdict

/-! Generate coherent verdict devices after binding the requested estimate. -/
namespace OwfCommit.V19RecordProofRootKit

open ClassicalInteraction V19GaugeProof
open V19RecordProofRequest (Query Prefix Packed Fresh RootInput cost fuel)
open V19RecordProofProgram (Devices Generates Allocation)
open V19GaugeProof.Emit (cellCode cellDecode cell_inverse cell_decoder)
open V19FreshProofSlot (good)
open V19AdaptiveProofTrial (Tagged Built Device)
open V19GuessProofCompile (Emits)
open V19HeavySourceEstimate (estimator)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofRelease
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r L c m p n j g k : X → ℕ} {u : X → Word}
    {v : Query L c → Word} {w : Enquiry L c m → Word}
    (P : Packed r u v) (T : RootInput r u w)
    (D : ∀ y : Query L c, V19GuessProofCompile.Device (2^p y.x))
    (W : ∀ z : Enquiry L c m, Device (p z.q.x) (n z.q.x+1))

structure Verifies (B : Board L c m p n) : Prop where
  test : ∀ z : Enquiry L c m, ∃ I, Same I (estimator (B.guess z.q).dilation
    (V19UniformEstimateCutoff.pairs (m z.q.x))) ∧
    Tagged (B.test z) rfl I (fun x _ => Test (m z.q.x) z.y x)

include P T in
theorem generate (fit : Fits r u) (R : Num r u r) (M : Num r u m)
    (N : Num r u (fun x => V19UniformEstimateCutoff.pairs (m x)))
    (Q : Num r u p) (U : Num r u n)
    (issued : Emits (cost r) v D) (trial : Built (fuel r) w W) :
    ∃ E : ∀ z : Enquiry L c m, Device (p z.q.x) 1,
      Generates (⟨D,W,E⟩ : Board L c m p n) r u v w ∧
        Verifies (⟨D,W,E⟩ : Board L c m p n) := by
  have A := P.access Fresh.q T.branch
  have H := T.branch.base
  have emit : Emits (fuel r) w (fun z : Enquiry L c m => D z.q) :=
    ⟨A.get issued.1,A.get issued.2⟩
  obtain ⟨E,ready,ok⟩ := V19GaugeProof.verdict
    (fun z : Enquiry L c m => D z.q) emit H.fit (H.get R) (H.get Q) (H.get N)
    (fun z => Test (m z.q.x) z.y)
    (fun _ S => V19TargetProofVerdict.fresh (fun z : Enquiry L c m => z.y)
      H.fit (H.get N) (H.get M) T.value S)
  exact ⟨E,⟨Q,plus fit U (number fit 1),P.code.base,A,issued,trial,ready⟩,⟨ok⟩⟩

theorem verified {B : Board L c m p n} (V : Verifies B)
    (h : Allocation B j g k) (z : Enquiry L c m)
    (trial : Instrument (Option (Bits (n z.q.x))) (2^p z.q.x))
    (estimate : Unit → Instrument (Option (Fin (Clock (m z.q.x)))) (2^p z.q.x))
    (T : ∃ J, Same J trial ∧ Tagged (B.trial z) rfl J (cellCode (n z.q.x)))
    (S : Same (estimator (B.guess z.q).dilation (V19UniformEstimateCutoff.pairs (m z.q.x)))
      (estimate ())) :
    V19FreshProofRead.RecordMatch trial estimate (Value (m z.q.x))
      (Threshold (m z.q.x)) (m z.q.x) z.y
      (V19SlotProofValid.start (p := p z.q.x) rfl (j z.q.x) (g z.q.x)) (repair h z) := by
  obtain ⟨I,H,A⟩ := V.test z
  exact correct h z trial estimate T ⟨I,fun E => (H E).trans (S E),A⟩

end
end OwfCommit.V19RecordProofRootKit
