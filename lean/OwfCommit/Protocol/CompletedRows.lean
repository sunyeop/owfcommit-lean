import OwfCommit.Binding.FallbackCheckpoint
import OwfCommit.Binding.FallbackMean
import OwfCommit.Binding.PublicPrefix
import OwfCommit.Opening.OpenedRecursion

/-! Separate completed native second-phase rows from the uniform fallback
of the selected executable copy, retaining the original path mass. -/
namespace OwfCommit.CompletedRows
open ClassicalInteraction NativePhaseHiding TwoPhaseCommitment TwoPhaseReplay SharedHiding
open ThresholdParameters PrefixHiding FallbackCheckpoint
open scoped BigOperators Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))
  {messages : Finset Message} (Q : ReplyPolicy messages)
private abbrev sched := ProtocolGrid.schedule K f
private abbrev S := (sched K f).setup n
private abbrev T := RootReplay.selectedCode K f h A
private abbrev N := (sched K f).inputPred n+1
private abbrev Sender := Bits ((S K f (n := n)).senderCoins ((sched K f).treeSender n))
private abbrev Early := FirstPath messages ((sched K f).firstRounds n)
private abbrev Late := ReplyPath (↥messages) ((sched K f).secondRounds n)
private abbrev View := ↥(SecondViews (S K f (n := n)) (T K f h A) Q)
private abbrev parse := FallbackLaw.split K f h A true

abbrev Tag (L : Type) := FallbackLaw.Other K f (n := n) → Early K f (n := n) (messages := messages) → L

def rawTag {L : Type} (tag : Tag K f (n := n) (messages := messages) L)
    (a : Sender K f (n := n) × Early K f (n := n) (messages := messages)) := tag (parse K f h A a.1).1 a.2

abbrev groups {L : Type} [Fintype L] (tag : Tag K f (n := n) (messages := messages) L) :=
  PublicPrefix.groups Q (S K f (n := n)) (T K f h A) (rawTag K f h A tag)

abbrev groupOf {L : Type} [Fintype L] (tag : Tag K f (n := n) (messages := messages) L) :=
  PublicPrefix.classify Q (S K f (n := n)) (T K f h A) (rawTag K f h A tag)

def path (a : Early K f (n := n) (messages := messages)) (q : Late K f (n := n) (messages := messages)) :
    SecondPath messages ((sched K f).firstRounds n) ((sched K f).secondRounds n) := (a.1,a.2,q)

/-- Original transition weight at the specified publicly observed row and
checkpoint class. The score can inspect every parsed coin except pad₂. -/
def atom {L : Type} [Fintype L] (tag : Tag K f (n := n) (messages := messages) L)
    (ctx : Transcript × L) (view : Transcript) (want : Option (Bits (N K f (n := n))))
    (a : Early K f (n := n) (messages := messages)) (q : Late K f (n := n) (messages := messages))
    (x : FallbackLaw.Other K f (n := n)) : ℝ :=
  let o := observe K f h A Q (path K f a q) x
  if (o.openingPrefix,tag x a) = ctx ∧ o.transcript = view ∧ o.completed = some want then o.weight else 0

/-- With `some index` this counts precisely the completed root records.
With `none` it counts the paths that use the fallback, before reading it. -/
def mass {L : Type} [Fintype L] (tag : Tag K f (n := n) (messages := messages) L)
    (ctx : Transcript × L) (view : Transcript) (want : Option (Bits (N K f (n := n)))) : ℝ :=
  ∑ a, ∑ q, mean fun s => atom K f h A Q tag ctx view want a q (parse K f h A s).1

private theorem actualWeight (s : Sender K f (n := n)) (p : SecondPath messages
    ((sched K f).firstRounds n) ((sched K f).secondRounds n)) :
    0 ≤ (checkpoint (S K f) (T K f h A) Q s p).weight := by
  unfold checkpoint
  dsimp only
  split
  · exact mul_nonneg (weightedPrefix_nonneg _ _ _ _ _) (mul_nonneg (Q.nonneg ..)
      (mul_nonneg (Q.nonneg ..) (mul_nonneg (Q.nonneg ..) (weightedPrefix_nonneg _ _ _ _ _))))
  · exact le_rfl

theorem mass_nonneg {L : Type} [Fintype L] (tag : Tag K f (n := n) (messages := messages) L)
    (ctx : Transcript × L) (view : Transcript) (want : Option (Bits (N K f (n := n)))) :
    0 ≤ mass K f h A Q tag ctx view want := by
  unfold mass mean
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ?_)
  unfold atom
  dsimp only
  split
  · have ok := actualWeight K f h A Q s (path K f a q)
    rw [checkpoint_eq K f h A Q] at ok
    exact ok
  · exact le_rfl

private theorem originalRow {L : Type} [Fintype L] (tag : Tag K f (n := n) (messages := messages) L)
    (ctx : ↥(groups K f h A Q tag)) (z : View K f h A Q × Bits (N K f (n := n)))
    (a : Early K f (n := n) (messages := messages)) (q : Late K f (n := n) (messages := messages))
    (s : Sender K f (n := n)) :
    (if groupOf K f h A Q tag (s,a) = ctx then
      if (checkpoint (S K f) (T K f h A) Q s (path K f a q)).index = some z.2 ∧
        secondView (S K f) (T K f h A) Q s (path K f a q) = z.1 then
          (checkpoint (S K f) (T K f h A) Q s (path K f a q)).weight else 0
      else 0) =
    atom K f h A Q tag ctx.val z.1.val (some z.2) a q (parse K f h A s).1 +
      (if (parse K f h A s).2 = z.2 then atom K f h A Q tag ctx.val z.1.val none a q (parse K f h A s).1 else 0) := by
  let o := observe K f h A Q (path K f a q) (parse K f h A s).1
  have group_eq : groupOf K f h A Q tag (s,a) = ctx ↔ (o.openingPrefix, tag (parse K f h A s).1 a) = ctx.val := by
    rw [Subtype.ext_iff]
    change ((firstCheckpoint Q (S K f) (T K f h A) (s,a)).1,_) = _ ↔ _
    have eq := firstCheckpoint_eq_prefix K f h A Q (path K f a q) s
    change (firstCheckpoint Q (S K f) (T K f h A) (s,a)).1 = o.openingPrefix at eq
    rw [eq]
    rfl
  have view_eq : secondView (S K f) (T K f h A) Q s (path K f a q) = z.1 ↔ o.transcript = z.1.val := by
    rw [Subtype.ext_iff]
    change (checkpoint (S K f) (T K f h A) Q s (path K f a q)).transcript = _ ↔ _
    rw [checkpoint_eq K f h A Q]
    rfl
  simp only [group_eq, view_eq, checkpoint_eq K f h A Q, atom, Observation.checkpoint]
  change (if _ then if (o.completed.map (fun opt : Option (Bits (N K f (n := n))) => opt.getD (parse K f h A s).2)) = some z.2 ∧
    o.transcript = z.1.val then o.weight else 0 else 0) =
    (if (o.openingPrefix,tag (parse K f h A s).1 a) = ctx.val ∧ o.transcript = z.1.val ∧
      o.completed = some (some z.2) then o.weight else 0) +
      (if (parse K f h A s).2 = z.2 then
        if (o.openingPrefix,tag (parse K f h A s).1 a) = ctx.val ∧ o.transcript = z.1.val ∧
          o.completed = some none then o.weight else 0 else 0)
  rcases status : o.completed with _ | ⟨_ | index⟩ <;>
    by_cases hg : (o.openingPrefix, tag (parse K f h A s).1 a) = ctx.val <;>
    by_cases hv : o.transcript = z.1.val <;>
    by_cases hb : (parse K f h A s).2 = z.2 <;>
    simp_all

/-- The measured second-phase row splits into its native completions and
the exact uniform contribution of the fallback. -/
theorem measuredBlock_eq {L : Type} [Fintype L] (tag : Tag K f (n := n) (messages := messages) L)
    (ctx : ↥(groups K f h A Q tag)) (z : View K f h A Q × Bits (N K f (n := n))) :
    measuredBlock Q (S K f) (T K f h A) (groupOf K f h A Q tag) ctx z =
      mass K f h A Q tag ctx.val z.1.val (some z.2) + mass K f h A Q tag ctx.val z.1.val none /
        Fintype.card (Bits (N K f (n := n))) := by
  unfold measuredBlock secondBlock
  simp only [Finset.ite_sum_zero]
  rw [mean_sum]
  simp_rw [mean_sum]
  unfold mass
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro q _
  rw [← FallbackMean.row K f h A true (atom K f h A Q tag ctx.val z.1.val none a q) z.2]
  unfold mean
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply congrArg
  exact Finset.sum_congr rfl (fun s _ => originalRow K f h A Q tag ctx z a q s)

/-- A typed first opening for every child and a schedule for its continuation.
Local likelihoods are evaluated with the actual receiver policy. -/
structure OpenedAt (prior : Transcript) where
  schedule : OpenedRecursion.RootSchedule A h ((sched K f).inputPred n)
  positive : ∀ i, 0 < ∑ x, OpenedRecursion.opened A (N K f (n := n)) h Q
    (schedule.children i).opening x
  disclosed : ∀ σ r, (S K f).recordedFirst (T K f h A) prior = some (σ,r) →
    ∃ top, ∃ ch : Fin (N K f (n := n)) → FirstTree,
      (T K f h A).firstProof r = FirstTree.parent top _ ch ∧
      ∀ i, (schedule.children i).opening.imagesAgree A (N K f (n := n)) h (ch i)

theorem OpenedAt.selected {prior : Transcript} (O : OpenedAt K f h A Q prior) (i : Fin (N K f (n := n))) :
    SelectedOpening.membership K f h A prior i = true →
      (O.schedule.children i).opening.selected A (N K f (n := n)) h = true := by
  cases rec : (S K f).recordedFirst (T K f h A) prior with
  | none => simp [SelectedOpening.membership, rec]
  | some pair =>
    rcases pair with ⟨σ,r⟩
    obtain ⟨top,ch,eq,images⟩ := O.disclosed σ r rec
    simp only [SelectedOpening.membership, rec]
    change OpeningMembership.rootPattern A true _ ((T K f h A).firstProof r) i = true → _
    rw [eq, OpenedRecursion.rootPattern_eq_selected A _ h top _ ch images]
    exact id

def OpenedAt.localRun {prior : Transcript} (O : OpenedAt K f h A Q prior) :
    Local (n := n) (SelectedOpening.membership K f h A prior) :=
  OpenedRecursion.RootSchedule.localRun Q O.schedule Q prior _ O.positive (O.selected K f h A Q)

structure Replay where
  Label : Type
  [finite : Fintype Label]
  tag : Tag K f (n := n) (messages := messages) Label
  opening : (t : ↥(groups K f h A Q tag)) →
    0 < measuredWeight Q (S K f) (T K f h A) (groupOf K f h A Q tag) t → OpenedAt K f h A Q t.val.1
  completed : ∀ t pos z, mass K f h A Q tag t.val z.1.val (some z.2) =
    measuredWeight Q (S K f) (T K f h A) (groupOf K f h A Q tag) t *
    Local.physicalLaw Q (S K f) (T K f h A) A t.val.1 ((opening t pos).localRun K f h A Q) z

attribute [instance] Replay.finite

def Replay.rows (R : Replay K f h A Q) : PublicPrefix.Rows Q (S K f) (T K f h A) A
    (SelectedOpening.membership K f h A) where
  Label := R.Label
  tag := rawTag K f h A R.tag
  childRun t pos := (R.opening t pos).localRun K f h A Q
  fallback t _ v := mass K f h A Q R.tag t.val v.val none
  fallback_nonneg t _ v := mass_nonneg K f h A Q R.tag t.val v.val none
  rows t pos z := (measuredBlock_eq K f h A Q R.tag t z).trans (by rw [R.completed t pos z])

end
end OwfCommit.CompletedRows
