import OwfCommit.Quantum.OutputChannel
import OwfCommit.Opening.OpeningMixture

/-!
# Changing the private representation of an opening

A channel that preserves the transcript, bit and witness commutes with either challenge.
Pulling back the final test along this channel preserves the acceptance probability in both
experiments.
-/
namespace OwfCommit.OpeningRepresentation

open Matrix OutputChannel
noncomputable section

/-- A change of private registers can add workspace, discard it or
    recode a basis. Every contributing amplitude carries the same
    classical transcript, opened bit and opening witness. -/
structure Map (S T : OpeningTest) where
  channel : Channel S.dim T.dim
  labels : ∀ k i a, channel.kraus k i a ≠ 0 →
    T.transcript i = S.transcript a ∧ T.bit i = S.bit a ∧ T.witness i = S.witness a
  prepared : T.state = channel.apply S.state
  finalTest : S.effect = channel.pullback T.effect

def Map.identity (S : OpeningTest) : Map S S where
  channel := {rank := 1, kraus := fun _ => 1, complete := by simp}
  labels _ i a h := by
    have hj : i = a := by by_contra hn; exact h (Matrix.one_apply_ne hn)
    subst a
    exact ⟨rfl,rfl,rfl⟩
  prepared := by simp [Channel.apply]
  finalTest := by simp [Channel.pullback]

private def keep (t : OpeningTest) (P : BitProtocol) (n : ℕ) (b : Bool) (i j : Fin t.dim) : Bool :=
  P.verify n (t.transcript i) (t.bit i) (t.witness i) &&
  P.verify n (t.transcript j) (t.bit j) (t.witness j) && (!b || (t.bit i == t.bit j))

theorem Map.challenge {S T} (L : Map S T) (P : BitProtocol) (n : ℕ) (b : Bool) :
    T.challengeState P n b = L.channel.apply (S.challengeState P n b) := by
  ext i j : 1
  have entry (C : Channel S.dim T.dim) (ρ : Operator S.dim) :
      C.apply ρ i j = ∑ k, ∑ a, ∑ z, C.kraus k i a * ρ a z * star (C.kraus k j z) := by
    simp only [Channel.apply, Matrix.sum_apply,Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
  change (if keep T P n b i j then T.state i j else 0) = _
  rw [L.prepared,entry,entry]
  have splitSum {ι : Type} [Fintype ι] (f : ι → ℂ) (p : Bool) :
      (if p then ∑ x, f x else 0) = ∑ x, (if p then f x else 0) := by cases p <;> simp
  rw [splitSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [splitSum]
  apply Finset.sum_congr rfl
  intro a _
  rw [splitSum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hi : L.channel.kraus k i a = 0
  · simp [hi]
  by_cases hj : L.channel.kraus k j z = 0
  · simp [hj]
  obtain ⟨hti,hbi,hwi⟩ := L.labels k i a hi
  obtain ⟨htj,hbj,hwj⟩ := L.labels k j z hj
  have hk : keep T P n b i j = keep S P n b a z := by simp [keep,hti,hbi,hwi,htj,hbj,hwj]
  change _ = _ * (if keep S P n b a z then S.state a z else 0) * _
  rw [hk]
  cases keep S P n b a z <;> simp

theorem Map.score {S T} (L : Map S T) (P : BitProtocol) (n : ℕ) (b : Bool) :
    OpeningMixture.score T P n b = OpeningMixture.score S P n b := by
  rw [OpeningMixture.score,OpeningMixture.score,L.challenge,L.channel.trace_dual,← L.finalTest]

end
end OwfCommit.OpeningRepresentation
