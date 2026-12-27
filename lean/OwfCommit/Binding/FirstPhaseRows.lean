import OwfCommit.Binding.SelectedFallback
import OwfCommit.Binding.FallbackMean

/-! First-phase fallback rows at the selected copy. -/
namespace OwfCommit.FirstPhaseRows
open ThresholdParameters RootReplay NativeHonestTree TwoPhaseCommitment TwoPhaseReplay
open SharedHiding ClassicalInteraction InteractiveHashing
open scoped BigOperators Classical
noncomputable section

private theorem tree_mean {H : HonestOpening.Primitives} {i k : ℕ} (S : CopySetup H i) (g : Bits k → ℝ) :
    mean (fun s => g (S.senderTreeTape s)) = mean g := by
  change mean (fun s => (fun p : Bits (i+1) × Bits S.seedWidth × Bits k => g p.2.2) (S.senderTapeEquiv s)) = _
  refine (mean_through (S.senderTapeEquiv (sender := k)) (fun p => g p.2.2)).trans ?_
  rw [mean_prod]
  simp only [mean_prod (fun a : Bits S.seedWidth × Bits k => g a.2), mean_const]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))
  {messages : Finset Message} (Q : ReplyPolicy messages)
private abbrev sched := ProtocolGrid.schedule K f
private abbrev S := (sched K f).setup n
private abbrev T := selectedCode K f h A
private abbrev N := (sched K f).inputPred n+1
private abbrev Path := ReplyPath (↥messages) ((sched K f).firstRounds n)
private abbrev View := ↥(FirstViews (T K f h A) Q)
private abbrev parse := FallbackLaw.split K f h A false

def nativeOutput (t : TwoPhaseTape) (p : Transcript) : Option (Bits (N K f (n := n))) :=
  let tree := t.firstTree (image (f n))
  (tree.completedRoot tree.firstOrder p).bind (fun r => decodeBits _ r.index)

private def run (t : TwoPhaseTape) (q : Path K f (n := n) (messages := messages)) : Transcript × ℝ :=
  weightedPrefix Q (send (t.firstTree (image (f n))).firstOrder) ((sched K f).firstRounds n) [] q

def mass (v : Transcript) (index : Option (Bits (N K f (n := n)))) : ℝ :=
  ∑ q : Path K f (n := n) (messages := messages), mean fun s =>
    let t := MembershipTape.nativeTape K f h A s
    let o := run K f Q t q
    if o.1 = v ∧ nativeOutput K f t o.1 = index then o.2 else 0

private theorem mass_nonneg (v : Transcript) (index : Option (Bits (N K f (n := n)))) :
    0 ≤ mass K f h A Q v index := by
  unfold mass mean
  refine Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ?_)
  dsimp only
  split
  · exact weightedPrefix_nonneg _ _ _ _ _
  · exact le_rfl

private theorem run_eq (s : Bits ((S K f (n := n)).senderCoins ((sched K f).treeSender n)))
    (q : Path K f (n := n) (messages := messages)) :
    firstRun (T K f h A) Q ((S K f).senderTreeTape s) q = run K f Q (MembershipTape.nativeTape K f h A s) q := by
  unfold firstRun run
  rw [funext (SelectedOpening.selected_firstSend K f h A s)]

private theorem point (z : View K f h A Q × Bits (N K f (n := n)))
    (s : Bits ((S K f (n := n)).senderCoins ((sched K f).treeSender n)))
    (q : Path K f (n := n) (messages := messages)) :
    let t := MembershipTape.nativeTape K f h A s
    let o := run K f Q t q
    let u := nativeOutput K f (n := n) t o.1
    let view := firstView (T K f h A) Q ((S K f).senderTreeTape s) q
    (if (view, (T K f h A).firstPrivate ((S K f).senderTreeTape s) view.val) = z then
      (firstRun (T K f h A) Q ((S K f).senderTreeTape s) q).2 else 0) =
    (if o.1 = z.1.val ∧ u = some z.2 then o.2 else 0) +
      (if (parse K f h A s).2 = z.2 then
        if o.1 = z.1.val ∧ u = none then o.2 else 0 else 0) := by
  dsimp only
  simp only [Prod.ext_iff, Subtype.ext_iff, firstView, run_eq, SelectedFallback.selected_firstPrivate, SelectedFallback.firstValue]
  let t := MembershipTape.nativeTape K f h A s
  let o := run K f Q t q
  let u := nativeOutput K f (n := n) t o.1
  let pad := (parse K f h A s).2
  change (if o.1 = z.1.val ∧ u.getD pad = z.2 then o.2 else 0) =
    (if o.1 = z.1.val ∧ u = some z.2 then o.2 else 0) +
      (if pad = z.2 then if o.1 = z.1.val ∧ u = none then o.2 else 0 else 0)
  cases hu : u <;> by_cases hv : o.1 = z.1.val <;> by_cases hb : pad = z.2 <;> simp [hv,hb]

theorem firstPrior_eq (z : View K f h A Q × Bits (N K f (n := n))) :
    firstPrior (T K f h A) Q z =
    mass K f h A Q z.1.val (some z.2) + mass K f h A Q z.1.val none / Fintype.card (Bits (N K f (n := n))) := by
  unfold firstPrior
  rw [← tree_mean (S K f)]
  rw [mean_sum]
  unfold mass
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  let fallback (x : FallbackLaw.Other K f (n := n)) :=
    let t := x.2.2.1
    let o := run K f Q t q
    if o.1 = z.1.val ∧ nativeOutput K f (n := n) t o.1 = none then o.2 else 0
  have fair := FallbackMean.row K f h A false fallback z.2
  convert_to _ = _ + mean (fun s => if (parse K f h A s).2 = z.2 then fallback (parse K f h A s).1 else 0) using 2
  · exact fair.symm
  unfold mean
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply congrArg
  exact Finset.sum_congr rfl (fun s _ => point K f h A Q z s q)

abbrev Completed (L : LocalRun (N K f (n := n)) (k n) (firstCoin A)) : Prop :=
  ∀ z : View K f h A Q × Bits (N K f (n := n)), mass K f h A Q z.1.val (some z.2) =
    ∑ c, if firstPublic Q (T K f h A) A L c = some z.1 then (firstRoot Q A L).law (c,z.2) else 0

def rows (L : LocalRun (N K f (n := n)) (k n) (firstCoin A)) (completed : Completed K f h A Q L) :
    FirstRows Q (T K f h A) A L where
  fallback v := mass K f h A Q v.val none
  nonneg v := mass_nonneg K f h A Q v.val none
  row z := (firstPrior_eq K f h A Q z).trans (by rw [completed z])

end
end OwfCommit.FirstPhaseRows
