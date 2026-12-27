import OwfCommit.Recording.ResponseSampler.Tree
import OwfCommit.Recording.ResponseSampler.Post

/-! Carry transcript membership through every live prefix and through the injected-key response. -/
namespace OwfCommit.ResponseSamplerTravel

open ClassicalInteraction MeasuredProgramPlan ResponseSamplerLocal
open ResponseSamplerLink
open ResponseSamplerEmbed (route pull_route pull_constant)
open ProverInstruments NativeSenderOpening PrivateStopping
open HeavyParentInstrument EffectBound UniformCollision
open TwoPhaseCommitment (Schedule)
open KeyInjection (Tape Rest inject)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerDriver (Driver Record Emitted Saved packet row saved emit before)
open BranchExecution FirstHitContinuation
open private OwfCommit.UniformCollision.replyTo OwfCommit.UniformCollision.routeStep
  OwfCommit.UniformCollision.arrivalRoute OwfCommit.UniformCollision.maskCode
  OwfCommit.UniformCollision.stepCode OwfCommit.UniformCollision.nativeStep from OwfCommit.Binding.Reduction.UniformCollision
open HeavyPrefixWorkspace (tree fixed successors)
open CommonPhysicalRoot (masks)
open ResponseSamplerReports (Here Carries Report)
open PreKeyExecution (boundary)
open ResponseSamplerRoute (select Select)
set_option maxRecDepth 2300
open ResponseSamplerReach (Ready)
open ResponseSamplerSubset (Tracks)
open ResponseSamplerTree (Prefix SavedAt)
open ResponseSamplerRoute (earlier arriving reply earlier_eq arriving_eq reply_eq native_eq)
open ResponseSamplerRound (step mask arrive native)
open ResponseSamplerSequence (earlierSteps beginAt tail tail_zero suffix_zero)
open ResponseSamplerPost (total offset later postTime post)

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
      (OwfCommit.UniformCollision.stepCode D A n R (select A n choose D project) active tape j (some x)) := by
  apply ResponseSamplerSubset.routed
  exact (ResponseSamplerReports.emit_live h hj x (ResponseSamplerReports.exists_tape hx.here)).change (g := row D project) (h.zero _)
    (OwfCommit.UniformCollision.routeStep D A n R (select A n choose D project) active tape j x)
    (earlier A n R choose active tape j x.transcript) rfl rfl
    (earlier_eq A n R choose active tape D project j x)
    (fun _ seen _ ok => ResponseSamplerTree.route hx seen ok)

include hj in
theorem mask_live (x : RowLabel D) (hx : Prefix D A n R tape j x) :
    Tracks (h.rel j) (h.rel (j+1)) (saved D project) (SavedAt D A n R tape j)
      (mask P j (some (row D project x))) P.block
      (OwfCommit.UniformCollision.maskCode D j (some x)) := by
  apply ResponseSamplerSubset.routed
  exact (ResponseSamplerReports.emit_live h hj x (ResponseSamplerReports.exists_tape hx.here)).change (g := saved D project) (h.zero _)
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
    apply ResponseSamplerDriver.routed
    exact (ResponseSamplerReports.emit_live h hi x
      (ResponseSamplerReports.exists_tape (hx x rfl))).forget.change (g := row D project) (h.zero _)
      (OwfCommit.UniformCollision.arrivalRoute D A n R (select A n choose D project) active tape i x)
      (arriving A n R choose active tape i x.transcript) rfl rfl
      (arriving_eq A n R choose active tape D project i x)

include hj in
theorem native_live (x : RowLabel D) :
    Live (h.rel j) (h.rel (j+1)) (row D project)
      (native P A n R tape j (some (row D project x))) P.sendTime
      (OwfCommit.UniformCollision.nativeStep D A n R tape j (some x)) := by
  have law := (h.send j hj x.transcript x.control).change (g := row D project) (h.zero _)
    (fun o => o.bind fun (m,c) => OwfCommit.UniformCollision.replyTo D A n R tape x.transcript
      ⟨m,c,x.memory⟩)
    (fun o => o.bind fun e => reply A n R tape x.transcript (e.1,e.2,project x.memory))
    rfl rfl (by rintro ⟨m,c⟩; exact native_eq A n R tape D project x (m,c))
  intro B E hb he linked
  exact h.weaken j _ _ hj (ResponseSamplerDriver.routed law B E hb he linked)
theorem prefix_live (j : ℕ) (hj : j ≤ N) :
    Tracks (h.rel 0) (h.rel j) (row D project) (Prefix D A n R tape j)
      (earlierSteps P A n R choose active tape (project D.initial) j) (j * P.block)
      (prefixCode D A n R (select A n choose D project) active tape j) := by
  induction j with
  | zero =>
    exact ResponseSamplerSubset.pure (f := row D project) ⟨[],C.control,D.initial⟩
      (ResponseSamplerTree.first tape)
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
    | some x => exact ResponseSamplerLink.pure (f := row D project) x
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
  let x := OwfCommit.UniformCollision.replyTo D A n R u m.transcript m.packet
  have fst := arrive_live P A n R choose active u D project h i fit x
    (fun _ ok => ResponseSamplerTree.after_key normal i key z m hx ok)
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
end OwfCommit.ResponseSamplerTravel
