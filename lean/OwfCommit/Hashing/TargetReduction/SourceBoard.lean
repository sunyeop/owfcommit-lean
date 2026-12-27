import OwfCommit.Hashing.TargetReduction.SourceKit
import OwfCommit.Hashing.TargetReduction.Verdict
import OwfCommit.Recording.TrialSubspace.Verdict

/-! The source verdict uses a new estimate at the chosen query. Its one output bit is computed at the measured slot's requested tolerance. -/
namespace OwfCommit.TargetReductionSourceKit

open ClassicalInteraction TrialSubspace
open RecorderControllerRequest (Query Prefix Packed Slot LocalInput cost ticks)
open RecorderControllerProgram (Devices Generates Allocation)
open TrialSubspace.Emit (record_decoder)
open AdaptiveTrial (Tagged)
open TrialWireBuild (joint)
open TrialWireValid (start)
open ResponseSamplerLabel (Reading width code decode decode_code)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open AdaptiveTrial (Built Device)
open GuessCircuitCompile (Emits)
open HeavySourceEstimate (estimator)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

variable {X : Type} {r L c m p n d z b j g k : X → ℕ} {u : X → Word}
    {v : Query L c → Word} {w : Enquiry L c m z b → Word}
    (P : Packed r u v) (T : LocalInput r u w)
    (D : ∀ y : Query L c, GuessCircuitCompile.Device (2^p y.x))
    (W : ∀ t : Enquiry L c m z b, Device (p t.q.x) (width (n t.q.x) (d t.q.x)))

structure Verifies (B : Board L c m p n d z b) : Prop where
  test : ∀ t : Enquiry L c m z b, ∃ I, Same I (estimator (B.guess t.q).dilation
    (UniformEstimateCutoff.pairs (m t.q.x))) ∧
    Tagged (B.test t) rfl I (fun y _ => Test (m t.q.x) t.y y)

include P T in
theorem generate (_fit : Fits r u) (R : Num r u r) (M : Num r u m)
    (N : Num r u (fun x => UniformEstimateCutoff.pairs (m x)))
    (Q : Num r u p) (U : Num r u (fun x => width (n x) (d x)))
    (issued : Emits (cost r) v D) (trial : Built (ticks r) w W) :
    ∃ E : ∀ t : Enquiry L c m z b, Device (p t.q.x) 1,
      Generates (⟨D,W,E⟩ : Board L c m p n d z b) r u v w ∧
        Verifies (⟨D,W,E⟩ : Board L c m p n d z b) := by
  have A := P.access Slot.q T.branch
  have H := T.branch.base
  have emit : Emits (ticks r) w (fun t : Enquiry L c m z b => D t.q) :=
    ⟨A.get issued.1,A.get issued.2⟩
  obtain ⟨E,ready,ok⟩ := TrialSubspace.verdict
    (fun t : Enquiry L c m z b => D t.q) emit H.fit (H.get R) (H.get Q) (H.get N)
    (fun t => Test (m t.q.x) t.y)
    (fun _ S => TargetReductionVerdict.source (fun t : Enquiry L c m z b => t.y)
      H.fit (H.get N) (H.get M) T.value S)
  exact ⟨E,⟨Q,U,P.code.base,A,issued,trial,ready⟩,⟨ok⟩⟩

theorem verified {B : Board L c m p n d z b} (V : Verifies B) (h : Allocation B j g k)
    (t : Enquiry L c m z b) {Y : Type} [Fintype Y]
    (J : Instrument Y (2^p t.q.x))
    (estimate : Instrument (Option (Fin (Clock (m t.q.x)))) (2^p t.q.x))
    (read : Option Y → Reading (n t.q.x) (d t.q.x))
    (T : Tagged (B.trial t) rfl J (fun y => code (n t.q.x) (d t.q.x) (read (some y))))
    (blank : code (n t.q.x) (d t.q.x) (read none) = fun _ => false)
    (S : Same (estimator (B.guess t.q).dilation (UniformEstimateCutoff.pairs (m t.q.x)))
      estimate) :
    ∃ I, Same I estimate ∧ ∃ a b, Valid J (joint J I) (Bank.label J read) (Test (m t.q.x) t.y)
      (start (p := p t.q.x) rfl (j t.q.x) (g t.q.x)) a b (components h t) := by
  obtain ⟨I,H,A⟩ := V.test t
  exact ⟨I,fun E => (H E).trans (S E),valid h t J I read T A blank⟩

end
end OwfCommit.TargetReductionSourceKit
