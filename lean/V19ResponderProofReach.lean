import V19ResponderProofRound
import V19CommonPhysicalRoot

/-! Local comparisons are required only on prefixes and mask packets of the public report tree. -/
namespace OwfCommit.V19ResponderProofReach

open ClassicalInteraction V19FlowProofPlan V19ResponderProofLocal
open V19ResponderProofLink
open V19ResponderProofEmbed (route pull_route pull_constant)
open ProverInstruments NativeSenderOpening V19PrivateStopping
open V19HeavyParentInstrument V19PropagateProof V19UniformCollision
open TwoPhaseCommitment (Schedule)
open V19KeyInjection (Tape Rest inject)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19ResponderProofDriver (Driver Record Emitted Saved packet row saved emit before)
open V19BranchExecution V19FirstHitContinuation
open private OwfCommit.V19UniformCollision.replyTo OwfCommit.V19UniformCollision.routeStep
  OwfCommit.V19UniformCollision.arrivalRoute OwfCommit.V19UniformCollision.maskCode
  OwfCommit.V19UniformCollision.stepCode OwfCommit.V19UniformCollision.nativeStep from V19UniformCollision
open V19HeavyPrefixWorkspace (tree fixed successors)
open V19CommonPhysicalRoot (masks)


variable {C : Circuit} {M : Type} {d k : ℕ}
    (P : Driver C M d k) (D : Recording C) (project : D.Memory → M)
    (A : Schedule) (n : ℕ) (R : PublicStop.Rule)

structure Ready (N : ℕ) where
  rel : ℕ → Relation C.memory d
  zero : ∀ j, rel j 0 0
  weaken : ∀ j B E, j < N → rel (j+1) B E → rel j B E
  post : ℕ → Transcript → Message → C.Control → D.Memory → Action D.Memory C.memory
  installed : D.postSend = some post
  capture : ∀ j, j < N → ∀ t c m, (t,c) ∈ tree C A n R j →
    Live (rel j) (rel (j+1)) (fun y => project y.2)
      (P.capture j t c (project m)) P.captureTime (Program.send (D.capture j t c m))
  send : ∀ j, j < N → ∀ t c, Live (rel (j+1)) (rel (j+1)) id
    (P.send j t c) P.sendTime (Program.send (C.send j t c))
  after : ∀ j, j < N → ∀ t m c v, (t,m,c) ∈ masks C A n R j →
    Live (rel (j+1)) (rel (j+1)) (fun y => project y.2)
      (P.post j t m c (project v)) P.postTime (Program.send (post j t m c v))
  reported : ∀ j, j < N → ∀ t c (h : List (Bits k)) e, h.length = P.sendTime →
    (P.send j t c).output h = some e → ∃ o, (C.send j t c).report o = some e


end
end OwfCommit.V19ResponderProofReach

