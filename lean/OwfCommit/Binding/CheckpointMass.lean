import OwfCommit.Opening.SelectedOpening

/-! The measured first-opening checkpoints retain the original probabilities
of the native phase-two membership patterns. -/
namespace OwfCommit.CheckpointMass

open ClassicalInteraction NativeRootHiding TwoPhaseCommitment SharedHiding
open ThresholdParameters RootReplay PrefixHiding
open scoped Classical

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (normal : output n 0 < n) (A : TreeThresholds (f n) (depth n))
  {messages : Finset Message} (Q : ReplyPolicy messages)

private abbrev S := (ProtocolGrid.schedule K f).setup n
private abbrev N := (ProtocolGrid.schedule K f).inputPred n+1
private abbrev T := selectedCode K f normal A

/-- Original sender-tape average of the actual first-prefix transition
weights, restricted to the indicated public checkpoint transcripts. -/
def retainedMass (keep : Transcript → Prop) : ℝ :=
  mean fun s : Bits ((S K f (n := n)).senderCoins ((ProtocolGrid.schedule K f).treeSender n)) =>
    ∑ a : FirstPath messages ((ProtocolGrid.schedule K f).firstRounds n),
      let p := firstCheckpoint Q (S K f) (T K f normal A) (s,a)
      if keep p.1 then p.2 else 0

private theorem retainedMass_mono {keep next : Transcript → Prop} (incl : ∀ p, keep p → next p) :
    retainedMass K f normal A Q keep ≤ retainedMass K f normal A Q next := by
  unfold retainedMass mean
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro a _
  dsimp only
  by_cases h : keep (firstCheckpoint Q (S K f) (T K f normal A) (s,a)).1
  · rw [ite_eq_left h, ite_eq_left (incl _ h)]
  · rw [ite_eq_right h]
    split
    · exact firstCheckpoint_nonneg Q (S K f) (T K f normal A) (s,a)
    · exact le_rfl

/-- Surviving checkpoints with a given membership pattern have at most
that pattern's mass in the original product sampler. -/
theorem pattern_mass (b : Fin (N K f (n := n)) → Bool) :
    retainedMass K f normal A Q (fun t => SelectedOpening.membership K f normal A t = b) ≤
      patternWeight (secondCoin A) b := by
  let classify := fun a : Raw (S K f (n := n)) (messages := messages)
      (r₁ := (ProtocolGrid.schedule K f).firstRounds n) (sender := (ProtocolGrid.schedule K f).treeSender n) =>
    SelectedOpening.membership K f normal A (firstCheckpoint Q (S K f) (T K f normal A) a).1
  have h := survives Q (S K f) (T K f normal A) classify id (MembershipTape.pattern K f normal A true)
    (secondCoin A) (SelectedOpening.recognize K f normal A Q)
    (MembershipTape.pattern_law K f normal A true) b
  simpa [measuredWeight, retainedMass, classify] using h

private theorem group_mass (keep : Finset (Fin (N K f (n := n)) → Bool)) :
    retainedMass K f normal A Q (fun t => SelectedOpening.membership K f normal A t ∈ keep) =
      ∑ b ∈ keep, retainedMass K f normal A Q (fun t => SelectedOpening.membership K f normal A t = b) := by
  unfold retainedMass mean
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let p := firstCheckpoint Q (S K f) (T K f normal A) (s,a)
  let b := SelectedOpening.membership K f normal A p.1
  change @ite ℝ (b ∈ keep) (Classical.propDecidable _) p.2 0 =
    ∑ x ∈ keep, @ite ℝ (b = x) (Classical.propDecidable _) p.2 0
  by_cases h : b ∈ keep
  · rw [ite_eq_left h, Finset.sum_eq_single b]
    · simp
    · intro x _ ne
      exact ite_eq_right (Ne.symm ne)
    · intro absent
      exact (absent h).elim
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    exact ite_eq_right (fun same : b = x => h (same.symm ▸ hx))

/-- The same domination holds for any collection of patterns. -/
theorem event_mass (keep : Finset (Fin (N K f (n := n)) → Bool)) :
    retainedMass K f normal A Q (fun t => SelectedOpening.membership K f normal A t ∈ keep) ≤
      (patternMeasure (N K f (n := n)) (secondCoin A)).real (↑keep : Set _) := by
  rw [← patternWeight_sum, group_mass]
  exact Finset.sum_le_sum fun b _ => pattern_mass K f normal A Q b

/-- One fixed public first opening is already charged to its unique
pattern in the original sampling law. -/
theorem checkpoint_mass (p : Transcript) :
    retainedMass K f normal A Q (· = p) ≤ patternWeight (secondCoin A) (SelectedOpening.membership K f normal A p) :=
  (retainedMass_mono K f normal A Q (fun _ h => congrArg (SelectedOpening.membership K f normal A) h)).trans
    (pattern_mass K f normal A Q _)

/-- The lower tail of the actual surviving checkpoints is bounded by the
unconditioned native independent-membership tail. -/
theorem bad_mass :
    retainedMass K f normal A Q (fun t => successes (SelectedOpening.membership K f normal A t) <
      secondThreshold (N K f (n := n)) (firstCoin A) NativePhaseHiding.delta) ≤
      badError (N K f (n := n)) NativePhaseHiding.delta := by
  let bad (b : Fin (N K f (n := n)) → Bool) : Prop :=
    successes b < secondThreshold (N K f (n := n)) (firstCoin A) NativePhaseHiding.delta
  let keep := Finset.univ.filter bad
  have cover := event_mass K f normal A Q keep
  have keep_set : (↑keep : Set _) = { b | bad b } := by ext b; simp [keep]
  rw [keep_set] at cover
  have tail := second_bad (Nat.zero_lt_succ ((ProtocolGrid.schedule K f).inputPred n))
    (firstCoin A : ℝ) (secondCoin A) (by norm_num [NativePhaseHiding.delta]) (secondCovered A)
  have mass := cover.trans tail
  simpa [keep, bad] using mass

end
end OwfCommit.CheckpointMass
