import V19ResponderProofRoute

/-! One-clock implementations for prefix, mask, arrival, and suffix actions. -/
namespace OwfCommit.V19ResponderProofRound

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
open V19ResponderProofDriver
open V19BranchExecution V19FirstHitContinuation
open private OwfCommit.V19UniformCollision.replyTo OwfCommit.V19UniformCollision.routeStep
  OwfCommit.V19UniformCollision.arrivalRoute OwfCommit.V19UniformCollision.maskCode
  OwfCommit.V19UniformCollision.stepCode OwfCommit.V19UniformCollision.nativeStep from V19UniformCollision

open V19ResponderProofRoute
variable {C : Circuit} {M : Type} {d k : ℕ} (P : Driver C M d k)
    (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
    (choose : Select A n M) (active : Active A n) (tape : Tape A n)

def step (j : ℕ) : Option (Record C M) → Plan (Option (Record C M)) d k
  | none => constant none
  | some x => V19ResponderProofLocal.map (emit P j x) (earlier A n R choose active tape j x.1)

def mask (P : Driver C M d k) (j : ℕ) : Option (Record C M) → Plan (Option (Saved C M)) d k
  | none => constant none
  | some x => V19ResponderProofLocal.map (emit P j x) (Option.map fun e => (x.1,e))

def arrive (i : Fin (A.copies.count n)) : Option (Record C M) → Plan (Option (Record C M)) d k
  | none => constant none
  | some x => V19ResponderProofLocal.map (emit P (answerAt A n i) x)
      (arriving A n R choose active tape i x.1)

def native (j : ℕ) : Option (Record C M) → Plan (Option (Record C M)) d k
  | none => constant none
  | some x => V19ResponderProofLocal.map (P.send j x.1 x.2.1)
      (fun o => o.bind fun e => reply A n R tape x.1 (e.1,e.2,x.2.2))

variable (D : Recording C) (project : D.Memory → M) {N : ℕ} (h : Ready P D project N)
    {j : ℕ} (hj : j < N)

include hj in
theorem step_live (x : RowLabel D) :
    Live (h.rel j) (h.rel (j+1)) (row D project)
      (step P A n R choose active tape j (some (row D project x))) P.block
      (OwfCommit.V19UniformCollision.stepCode D A n R (select A n choose D project) active tape j (some x)) := by
  apply routed
  exact (emit_live P D project h hj x).change (g := row D project) (h.zero _)
    (OwfCommit.V19UniformCollision.routeStep D A n R (select A n choose D project) active tape j x)
    (earlier A n R choose active tape j x.transcript) rfl rfl
    (earlier_eq A n R choose active tape D project j x)

include hj in
theorem mask_live (x : RowLabel D) :
    Live (h.rel j) (h.rel (j+1)) (saved D project)
      (mask P j (some (row D project x))) P.block
      (OwfCommit.V19UniformCollision.maskCode D j (some x)) := by
  apply routed
  exact (emit_live P D project h hj x).change (g := saved D project) (h.zero _)
    (Option.map (fun e => ⟨x.transcript,e⟩)) (Option.map (fun e => (x.transcript,e))) rfl rfl
    (fun _ => rfl)

theorem arrive_live (i : Fin (A.copies.count n)) (hi : answerAt A n i < N)
    (x : Option (RowLabel D)) :
    Live (h.rel (answerAt A n i)) (h.rel (answerAt A n i+1)) (row D project)
      (arrive P A n R choose active tape i (x.map (row D project))) P.block
      (arriveCode D A n R (select A n choose D project) active tape i x) := by
  cases x with
  | none => exact none_live (h.zero _)
  | some x =>
    apply routed
    exact (emit_live P D project h hi x).change (g := row D project) (h.zero _)
      (OwfCommit.V19UniformCollision.arrivalRoute D A n R (select A n choose D project) active tape i x)
      (arriving A n R choose active tape i x.transcript) rfl rfl
      (arriving_eq A n R choose active tape D project i x)

include hj in
theorem native_live (x : RowLabel D) :
    Live (h.rel j) (h.rel (j+1)) (row D project)
      (native P A n R tape j (some (row D project x))) P.sendTime
      (OwfCommit.V19UniformCollision.nativeStep D A n R tape j (some x)) := by
  have law := (h.send j hj x.transcript x.control).change (g := row D project) (h.zero _)
    (fun o => o.bind fun (m,c) => OwfCommit.V19UniformCollision.replyTo D A n R tape x.transcript
      ⟨m,c,x.memory⟩)
    (fun o => o.bind fun e => reply A n R tape x.transcript (e.1,e.2,project x.memory))
    rfl rfl (by rintro ⟨m,c⟩; exact native_eq A n R tape D project x (m,c))
  intro B E hb he linked
  exact h.weaken j _ _ hj (routed law B E hb he linked)

end
end OwfCommit.V19ResponderProofRound
