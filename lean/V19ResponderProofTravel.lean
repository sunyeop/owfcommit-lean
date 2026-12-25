import V19ResponderProofTree
import V19ResponderProofPost

/-! Carry transcript membership through every live prefix and through the injected-key response. -/
namespace OwfCommit.V19ResponderProofTravel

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
open V19ResponderProofReports (Here Carries Report)
open V19PreKeyExecution (boundary)
open V19ResponderProofRoute (select Select)
set_option maxRecDepth 2300
open V19ResponderProofReach (Ready)
open V19ResponderProofSubset (Tracks)
open V19ResponderProofTree (Prefix SavedAt)
open V19ResponderProofRoute (earlier arriving reply earlier_eq arriving_eq reply_eq native_eq)
open V19ResponderProofRound (step mask arrive native)
open V19ResponderProofSequence (earlierSteps beginAt tail tail_zero suffix_zero)
open V19ResponderProofPost (total offset later postTime post)

section Before
variable {C : Circuit} {M : Type} {d k : ℕ} (P : Driver C M d k)
    (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
    (choose : Select A n M) (active : Active A n) (tape : Tape A n)

variable (D : Recording C) (project : D.Memory → M) {N : ℕ} (h : Ready P D project A n R N)
    {j : ℕ} (hj : j < N)

include hj in
theorem step_live (x : RowLabel D) (hx : Prefix D A n R tape j x) :
    Tracks (h.rel j) (h.rel (j+1)) (row D project) (Prefix D A n R tape (j+1))
      (step P A n R choose active tape j (some (row D project x))) P.block
      (OwfCommit.V19UniformCollision.stepCode D A n R (select A n choose D project) active tape j (some x)) := by
  apply V19ResponderProofSubset.routed
  exact (V19ResponderProofReports.emit_live h hj x (V19ResponderProofReports.exists_tape hx.here)).change (g := row D project) (h.zero _)
    (OwfCommit.V19UniformCollision.routeStep D A n R (select A n choose D project) active tape j x)
    (earlier A n R choose active tape j x.transcript) rfl rfl
    (earlier_eq A n R choose active tape D project j x)
    (fun _ seen _ ok => V19ResponderProofTree.route hx seen ok)

include hj in
theorem mask_live (x : RowLabel D) (hx : Prefix D A n R tape j x) :
    Tracks (h.rel j) (h.rel (j+1)) (saved D project) (SavedAt D A n R tape j)
      (mask P j (some (row D project x))) P.block
      (OwfCommit.V19UniformCollision.maskCode D j (some x)) := by
  apply V19ResponderProofSubset.routed
  exact (V19ResponderProofReports.emit_live h hj x (V19ResponderProofReports.exists_tape hx.here)).change (g := saved D project) (h.zero _)
    (Option.map (fun e => ⟨x.transcript,e⟩)) (Option.map (fun e => (x.transcript,e))) rfl rfl
    (fun _ => rfl) (by
      intro e seen m ok
      cases ok
      exact ⟨x,hx,rfl,seen⟩)


theorem arrive_live (i : Fin (A.copies.count n)) (hi : answerAt A n i < N)
    (x : Option (RowLabel D))
    (hx : ∀ y, x = some y → Here D A n R tape (answerAt A n i) y) :
    Live (h.rel (answerAt A n i)) (h.rel (answerAt A n i+1)) (row D project)
      (arrive P A n R choose active tape i (x.map (row D project))) P.block
      (arriveCode D A n R (select A n choose D project) active tape i x) := by
  cases x with
  | none => exact none_live (h.zero _)
  | some x =>
    apply V19ResponderProofDriver.routed
    exact (V19ResponderProofReports.emit_live h hi x
      (V19ResponderProofReports.exists_tape (hx x rfl))).forget.change (g := row D project) (h.zero _)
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
  exact h.weaken j _ _ hj (V19ResponderProofDriver.routed law B E hb he linked)
theorem prefix_live (j : ℕ) (hj : j ≤ N) :
    Tracks (h.rel 0) (h.rel j) (row D project) (Prefix D A n R tape j)
      (earlierSteps P A n R choose active tape (project D.initial) j) (j * P.block)
      (prefixCode D A n R (select A n choose D project) active tape j) := by
  induction j with
  | zero =>
    exact V19ResponderProofSubset.pure (f := row D project) ⟨[],C.control,D.initial⟩
      (V19ResponderProofTree.first tape)
  | succ j ih =>
    rw [earlierSteps,prefixCode,Nat.succ_mul]
    apply (ih (by omega)).bind
    · rfl
    · rfl
    exact step_live P A n R choose active tape D project h hj

theorem begin_live (i : Fin (A.copies.count n)) (z : Rest A n i)
    (fit : boundary A n i < N) :
    Tracks (h.rel 0) (h.rel (boundary A n i+1)) (saved D project)
      (SavedAt D A n R (inject A n i (fun _ => false) z) (boundary A n i))
      (beginAt P A n R choose active i z (project D.initial)) ((boundary A n i+1)*P.block)
      (prepare D A n R (select A n choose D project) active i z) := by
  unfold beginAt prepare
  rw [Nat.succ_mul]
  apply (prefix_live P A n R choose active (inject A n i (fun _ => false) z)
    D project h _ fit.le).bind
  · rfl
  · rfl
  exact mask_live P A n R _ D project h fit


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

end Before


section Arrival
variable {C : Circuit} {M : Type} {d k : ℕ} (P : Driver C M d k)
    (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
    (choose : Select A n M) (active : Active A n) (i : Fin (A.copies.count n))
    (key : Bits (A.setup n).keyWidth) (z : Rest A n i)

variable (D : Recording C) (project : D.Memory → M)
    (h : Ready P D project A n R (total A n R))

theorem post_live (normal : A.normal n = true) (fit : offset A n i ≤ total A n R) (m : SavedLabel D)
    (hx : SavedAt D A n R (inject A n i (fun _ => false) z) (boundary A n i) m) :
    Live (h.rel (answerAt A n i)) (h.rel (total A n R)) (row D project)
      (post P A n R choose active i key z (saved D project m)) (postTime P A n R i)
      (postKey D A n R (select A n choose D project) active i key z (some m)) := by
  let u := inject A n i key z
  let x := OwfCommit.V19UniformCollision.replyTo D A n R u m.transcript m.packet
  have fst := arrive_live P A n R choose active u D project h i fit x
    (fun _ ok => V19ResponderProofTree.after_key normal i key z m hx ok)
  have ht : offset A n i + later A n R i = total A n R := Nat.add_sub_of_le fit
  intro B E hb he linked
  unfold post postTime postKey resume
  rw [pull_continueWith,pull_continueWith,pull_constant,eval_bind]
  dsimp only [saved]
  rw [reply_eq]
  apply fst
  · exact (suffix_zero A n R u D _ _ B).trans hb
  · exact (tail_zero P A n R u _ _ E).trans he
  intro p
  refine tail_live P A n R u D project h (some p) (offset A n i) (later A n R i)
    ht.le B E hb he ?_
  rw [ht]
  exact linked

end Arrival

end
end OwfCommit.V19ResponderProofTravel
