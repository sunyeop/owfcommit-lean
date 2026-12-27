import OwfCommit.Commitment.PrefixHiding

/-! Index every second-phase continuation by its public first transcript.
An extra finite label may refine a transcript when a conditional calculation
needs additional information. -/
namespace OwfCommit.PublicPrefix
open NativePhaseHiding TwoPhaseReplay ClassicalInteraction TwoPhaseCommitment PrefixHiding ThresholdParameters
open scoped Classical
noncomputable section

variable {H : HonestOpening.Primitives} {input r₁ r₂ sender receiver : ℕ}
  {messages : Finset Message} (Q : ReplyPolicy messages) (S : CopySetup H input)
  (T : TreeCode H input r₁ r₂ sender receiver)

private abbrev Sample := Raw S (messages := messages) (r₁ := r₁) (sender := sender)

def groups {L : Type} [Fintype L] (tag : Sample (messages := messages) (r₁ := r₁) (sender := sender) S → L) :=
  Finset.univ.image (fun a => ((firstCheckpoint Q S T a).1, tag a))

def classify {L : Type} [Fintype L] (tag : Sample (messages := messages) (r₁ := r₁) (sender := sender) S → L)
    (a : Sample (messages := messages) (r₁ := r₁) (sender := sender) S) : ↥(groups Q S T tag) :=
  ⟨((firstCheckpoint Q S T a).1, tag a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩

variable {n d₀ : ℕ} {f₀ : Bits n → Bits d₀}

private def emptyRun (pattern : Fin (input+1) → Bool) : Local (n := n) pattern where
  X := Unit
  M := Unit
  tapes _ _ := 0
  nonneg _ _ := le_rfl
  mass _ := by simp
  child _ := .abort
  run := .abort _
  legal := trivial
  trace _ := []
  selected _ _ _ score := by cases score; unfold NativeNodeHiding.weakRate; positivity

structure Rows (A : TreeThresholds f₀ (depth n)) (member : Transcript → Fin (input+1) → Bool) where
  Label : Type
  [finite : Fintype Label]
  tag : Sample (messages := messages) (r₁ := r₁) (sender := sender) S → Label
  childRun : (v : ↥(groups Q S T tag)) → 0 < measuredWeight Q S T (classify Q S T tag) v →
    Local (n := n) (member v.val.1)
  fallback : (v : ↥(groups Q S T tag)) → 0 < measuredWeight Q S T (classify Q S T tag) v →
    ↥(SecondViews S T Q) → ℝ
  fallback_nonneg : ∀ t h v, 0 ≤ fallback t h v
  rows : ∀ t h z, measuredBlock Q S T (classify Q S T tag) t z =
    measuredWeight Q S T (classify Q S T tag) t *
      Local.physicalLaw Q S T A t.val.1 (childRun t h) z +
      fallback t h z.1 / Fintype.card (Bits (input+1))

attribute [instance] Rows.finite

def Rows.continuation {A : TreeThresholds f₀ (depth n)} {member : Transcript → Fin (input+1) → Bool}
    (tape : Bits (S.senderCoins sender) → Fin (input+1) → Bool) (R : Rows Q S T A member)
    (correct : ∀ a, 0 < (firstCheckpoint Q S T a).2 → member (firstCheckpoint Q S T a).1 = tape a.1) :
    Continuation Q S T A tape where
  Context := ↥(groups Q S T R.tag)
  classify := classify Q S T R.tag
  transcript v := v.val.1
  membership v := member v.val.1
  recognize a h := ⟨rfl, correct a h⟩
  childRun t := if h : 0 < measuredWeight Q S T (classify Q S T R.tag) t then R.childRun t h
    else emptyRun (member t.val.1)
  fallback t v := if h : 0 < measuredWeight Q S T (classify Q S T R.tag) t then R.fallback t h v else 0
  fallback_nonneg t v := by split <;> first | exact R.fallback_nonneg _ _ _ | exact le_rfl
  rows t z := by
    by_cases h : 0 < measuredWeight Q S T (classify Q S T R.tag) t
    · simpa only [h, ↓reduceDIte] using R.rows t h z
    · have zero := le_antisymm (le_of_not_gt h) (measuredWeight_nonneg Q S T _ t)
      simp [zero, measuredBlock_zero Q S T _ t zero z]

end
end OwfCommit.PublicPrefix
