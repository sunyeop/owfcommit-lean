import V19ResponderProofRound

/-! Induction on both sides of the selected key cut preserves the changing state relation. -/
namespace OwfCommit.V19ResponderProofSequence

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

open V19ResponderProofRoute V19ResponderProofRound
open V19PreKeyExecution (boundary)

variable {C : Circuit} {M : Type} {d k : ℕ} (P : Driver C M d k)
    (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
    (choose : Select A n M) (active : Active A n) (tape : Tape A n)

abbrev initial (C : Circuit) (m : M) : Record C M := ([],C.control,m)

def earlierSteps (m : M) : ℕ → Plan (Option (Record C M)) d k
  | 0 => constant (some (initial C m))
  | j+1 => bind (earlierSteps m j) (j * P.block) (step P A n R choose active tape j)

def beginAt (i : Fin (A.copies.count n)) (z : Rest A n i) (m : M) :
    Plan (Option (Saved C M)) d k :=
  let j := boundary A n i
  let u := inject A n i (fun _ => false) z
  bind (earlierSteps P A n R choose active u m j) (j * P.block) (mask P j)

variable (D : Recording C) (project : D.Memory → M) {N : ℕ} (h : Ready P D project N)

theorem prefix_live (j : ℕ) (hj : j ≤ N) :
    Live (h.rel 0) (h.rel j) (row D project)
      (earlierSteps P A n R choose active tape (project D.initial) j) (j * P.block)
      (prefixCode D A n R (select A n choose D project) active tape j) := by
  induction j with
  | zero => exact V19ResponderProofLink.pure (f := row D project) ⟨[],C.control,D.initial⟩
  | succ j ih =>
    rw [earlierSteps,prefixCode,Nat.succ_mul]
    apply (ih (by omega)).bind
    · rfl
    · rfl
    exact step_live P A n R choose active tape D project h hj

theorem begin_live (i : Fin (A.copies.count n)) (z : Rest A n i)
    (fit : boundary A n i < N) :
    Live (h.rel 0) (h.rel (boundary A n i+1)) (saved D project)
      (beginAt P A n R choose active i z (project D.initial)) ((boundary A n i+1)*P.block)
      (prepare D A n R (select A n choose D project) active i z) := by
  unfold beginAt prepare
  rw [Nat.succ_mul]
  apply (prefix_live P A n R choose active (inject A n i (fun _ => false) z)
    D project h _ fit.le).bind
  · rfl
  · rfl
  exact mask_live P D project h fit

variable (i : Fin (A.copies.count n))

def tail (p : Option (Record C M)) (offset : ℕ) :
    ℕ → Plan (Option (Record C M)) d k
  | 0 => constant p
  | r+1 => bind (tail p offset r) (r * P.sendTime) (native P A n R tape (offset+r))

theorem tail_live (p : Option (RowLabel D)) (offset r : ℕ) (fit : offset+r ≤ N) :
    Live (h.rel offset) (h.rel (offset+r)) (row D project)
      (tail P A n R tape (p.map (row D project)) offset r) (r * P.sendTime)
      (suffixCode D A n R tape offset p r) := by
  induction r with
  | zero =>
    cases p with
    | none => exact none_live (h.zero _)
    | some x => exact V19ResponderProofLink.pure (f := row D project) x
  | succ r ih =>
    rw [tail,suffixCode,Nat.succ_mul]
    apply (ih (by omega)).bind
    · rfl
    · rfl
    exact native_live P A n R tape D project h fit

theorem tail_zero (offset r : ℕ) (E : Option (Record C M) → Operator d) :
    eval (tail P A n R tape none offset r) (r*P.sendTime) [] E = E none := by
  induction r generalizing E with
  | zero => rw [tail,eval_constant]
  | succ r ih =>
    rw [tail,Nat.succ_mul,eval_bind,ih]
    exact eval_constant none _ _ _

theorem suffix_zero (offset r : ℕ) (E : Option (RowLabel D) → Operator C.memory) :
    pull (suffixCode D A n R tape offset none r) E = E none := by
  induction r generalizing E with
  | zero => exact pull_constant none _
  | succ r ih =>
    rw [suffixCode,pull_continueWith,ih]
    exact pull_constant none _

end
end OwfCommit.V19ResponderProofSequence

