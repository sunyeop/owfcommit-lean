import OwfCommit.Recording.Controller.Program
import OwfCommit.Recording.TrialSubspace.Native
import OwfCommit.Recording.TrialSubspace.Codec

/-! A source request supplies an estimate, a slot and a seed. The recorded reading drives repair and only its survival flag is returned. -/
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
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1100000
set_option maxRecDepth 2800

abbrev Clock (m : ℕ) := 2*(UniformEstimateCutoff.pairs m + 1)+1
abbrev Test (m : ℕ) (y : Fin (Clock m)) :=
  TrialSubspace.sourceAccept (UniformEstimateCutoff.pairs m) m y

abbrev Enquiry {X : Type} (L c m z b : X → ℕ) := Slot L c (Clock ∘ m) z b

abbrev Board {X : Type} (L c m p n d z b : X → ℕ) :=
  Devices p (fun x => width (n x) (d x)) (Query.x (L := L) (c := c))
    (Slot.q (e := Clock ∘ m) (z := z) (b := b))

variable {X : Type} {r L c m p n d z b j g k : X → ℕ} {u : X → Word}
    {B : Board L c m p n d z b} (h : Allocation B j g k)

def components (t : Enquiry L c m z b) :=
  (h.kit t).components (code (n t.q.x) (d t.q.x)) (decode (n t.q.x) (d t.q.x))

def operation (t : Enquiry L c m z b) := TrialSubspace.source (components h t) (m t.q.x)

theorem valid (t : Enquiry L c m z b) {Y : Type} [Fintype Y]
    (J : Instrument Y (2^p t.q.x))
    (I : Instrument (Option (Fin (Clock (m t.q.x)))) (2^p t.q.x))
    (read : Option Y → Reading (n t.q.x) (d t.q.x))
    (T : Tagged (B.trial t) rfl J (fun y => code (n t.q.x) (d t.q.x) (read (some y))))
    (V : Tagged (B.test t) rfl I (fun y _ => Test (m t.q.x) t.y y))
    (blank : code (n t.q.x) (d t.q.x) (read none) = fun _ => false) :
    ∃ a b, Valid J (joint J I) (Bank.label J read) (Test (m t.q.x) t.y)
      (start (p := p t.q.x) rfl (j t.q.x) (g t.q.x)) a b (components h t) := by
  have law := RecorderControllerKit.paired (B.trial t) (B.test t)
    (h.enough t).left (h.enough t).right (h.enough t).trial (h.enough t).estimate
    (h.left t.q.x) (h.right t.q.x) (h.enough t).compare
    J I read (Test (m t.q.x) t.y) (code (n t.q.x) (d t.q.x)) T V blank
  exact RecorderControllerKit.Certified.valid (h.kit t)
    (code (n t.q.x) (d t.q.x)) (decode (n t.q.x) (d t.q.x))
    J I rfl _ _ (decode_code (n t.q.x) (d t.q.x)) law

variable {v : Query L c → Word} {w : Enquiry L c m z b → Word}
    (A : Generates B r u v w) (J : Num r u j) (G : Num r u g) (K : Num r u k)

attribute [local irreducible] TrialSubspace.source RecorderControllerKit.Kit.components

include A h J G K in
theorem serves (M : Num r u m) :
    Serves (ticks r) w (fun t => (operation h t).plan) (fun t => duration (m t.q.x))
      (fun _ a => [a]) := by
  have H := A.query.trans A.request
  have U := RecorderControllerProgram.uniform A h J G K
  unfold operation components
  exact RecorderControllerKit.Uniform.source (T := h.kit)
    (Z := fun t : Enquiry L c m z b => Reading (n t.q.x) (d t.q.x))
    (f := fun t => m t.q.x) (code := fun t => code (n t.q.x) (d t.q.x))
    (decode := fun t => decode (n t.q.x) (d t.q.x))
    U A.request.fit (H.get M) (record_decoder
      (n := fun t : Enquiry L c m z b => n t.q.x) (b := fun t => d t.q.x) (H.get A.bits))

end
end OwfCommit.TargetReductionSourceKit
