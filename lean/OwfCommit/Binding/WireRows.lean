import OwfCommit.Binding.FirstPhaseRows
import OwfCommit.Trees.SubtreeWire

/-! The receiver's original probability of a completed native transcript. -/
namespace OwfCommit.WireRows
open ClassicalInteraction TwoPhaseReplay NativeHonestTree SharedHiding ThresholdParameters
open scoped Classical BigOperators
noncomputable section

def Follows (send : Transcript → Message) (prior : Transcript) : Transcript → Prop
  | [] => True
  | (a,b) :: rest => send prior = a ∧ Follows send (prior ++ [(a,b)]) rest

theorem follows_iff (send : Transcript → Message) (p w : Transcript) :
    Follows send p w ↔ ∀ i (hi : i < w.length), send (p ++ w.take i) = (w[i]).1 := by
  induction w generalizing p with
  | nil => simp [Follows]
  | cons ab tail ih =>
    rcases ab with ⟨a,b⟩
    rw [Follows, ih]
    constructor
    · rintro ⟨now,rest⟩ i hi
      cases i with
      | zero => simpa using now
      | succ i => simpa [List.append_assoc] using rest i (by simpa using hi)
    · intro h
      constructor
      · have e := h 0 (by simp)
        change send (p ++ []) = a at e
        simpa using e
      · intro i hi
        have e := h (i+1) (by simpa using hi)
        change send (p ++ (a,b)::tail.take i) = (tail[i]).1 at e
        simpa [List.append_assoc] using e

variable {messages : Finset Message} (Q : ReplyPolicy messages)

private theorem extendsPrior (send : Transcript → Message) (k : ℕ) (p : Transcript)
    (path : ReplyPath (↥messages) k) :
    p <+: (weightedPrefix Q send k p path).1 := by
  induction k generalizing p with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    rcases path with _ | ⟨b,q⟩
    · exact List.prefix_refl _
    · exact (List.prefix_append p _).trans (ih _ q)

private def atom (send : Transcript → Message) (k : ℕ) (p target : Transcript) :=
  ∑ q : ReplyPath (↥messages) k, if (weightedPrefix Q send k p q).1 = target then
    (weightedPrefix Q send k p q).2 else 0

private theorem off (send : Transcript → Message) (k : ℕ) (p target : Transcript) (mismatch : ¬ p <+: target) :
    atom Q send k p target = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  have ne : (weightedPrefix Q send k p q).1 ≠ target := by
    intro eq
    exact mismatch (eq ▸ extendsPrior Q send k p q)
  simp [ne]

private theorem atom_step (send : Transcript → Message) (k : ℕ) (p target : Transcript) :
    atom Q send (k+1) p target =
    ∑ b : ↥messages, Q.transition p (send p) (some b) * atom Q send k (p ++ [(send p,b.val)]) target := by
  unfold atom
  change (∑ q : Option (↥messages × ReplyPath (↥messages) k), _) = _
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  by_cases eq : p = target <;> simp [weightedPrefix, Finset.mul_sum, mul_ite, eq]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hw : (weightedPrefix Q send k (p ++ [(send p,b.val)]) q).1 = target <;> simp [hw]

/-- Summing all adversarial reply paths that realize one fixed wire gives
its chronological receiver weight when length and sender messages agree. -/
theorem path_mass (send : Transcript → Message) (k : ℕ) (p w : Transcript) :
    (∑ q : ReplyPath (↥messages) k, if (weightedPrefix Q send k p q).1 = p ++ w then
      (weightedPrefix Q send k p q).2 else 0) =
    if w.length = k ∧ Follows send p w then wireMass Q p w else 0 := by
  change atom Q send k p (p++w) = _
  induction k generalizing p w with
  | zero =>
    cases w with
    | nil =>
      simp [atom, weightedPrefix, Follows, wireMass]
      exact Fintype.card_eq_one_iff.mpr ⟨(),fun x => by cases x; rfl⟩
    | cons a w => simp [atom, weightedPrefix]
  | succ k ih =>
    rw [atom_step]
    cases w with
    | nil =>
      have away (b : ↥messages) : ¬ p ++ [(send p,b.val)] <+: p ++ [] := by
        intro bad
        have le := bad.length_le
        simp at le
      have zero (b : ↥messages) := off Q send k _ _ (away b)
      simp only [zero, mul_zero, Finset.sum_const_zero, List.length_nil, Nat.zero_ne_add_one, false_and, ite_false]
    | cons ab rest =>
      obtain ⟨a,b⟩ := ab
      have away (r : ↥messages) (hne : (send p,r.val) ≠ (a,b)) :
          ¬ p ++ [(send p,r.val)] <+: p ++ (a,b)::rest := by
        rintro ⟨t,ht⟩
        apply hne
        have eq := List.append_cancel_left (show p ++ (a,b)::rest = p ++ (send p,r.val)::t by
          simpa [List.append_assoc] using ht.symm)
        exact (List.cons.inj eq).1.symm
      by_cases hm : send p = a
      · by_cases hb : b ∈ messages
        · rw [Finset.sum_eq_single (⟨b,hb⟩ : ↥messages)]
          · rw [show p ++ (a,b)::rest = (p ++ [(send p,b)]) ++ rest by simp [hm], ih]
            simp [Follows, hm, wireMass, replyMass, hb, mul_ite]
          · intro r _ ne
            rw [off Q send k _ _ (away r (by
              intro eq; exact ne (Subtype.ext (congrArg Prod.snd eq)))), mul_zero]
          · simp
        · have no (r : ↥messages) : (send p,r.val) ≠ (a,b) := by
            intro e
            have eq : r.val = b := congrArg Prod.snd e
            exact hb (eq ▸ r.property)
          have zero (r : ↥messages) := off Q send k _ _ (away r (no r))
          simp only [zero, mul_zero, Finset.sum_const_zero]
          simp [Follows, hm, wireMass, replyMass, hb]
      · have no (r : ↥messages) : (send p,r.val) ≠ (a,b) := fun e => hm (congrArg Prod.fst e)
        have zero (r : ↥messages) := off Q send k _ _ (away r (no r))
        simp [zero, Follows, hm]

section Selected
open FirstPhaseRows NativeSubtreeHiding
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))
private abbrev sched := ProtocolGrid.schedule K f
private abbrev N := (sched K f).inputPred n+1
private abbrev tree := MembershipTape.nativeTape K f h A

private theorem output_follows (t : TwoPhaseTape) (w : Transcript) (idx : Bits (N K f (n := n)))
    (good : nativeOutput K f t w = some idx) :
    Follows (send (t.firstTree (image (f n))).firstOrder) [] w := by
  let jobs := (t.firstTree (image (f n))).firstOrder
  obtain ⟨records,done⟩ : ∃ records, NativeHonestTree.run jobs [] w = .complete records := by
    cases eq : NativeHonestTree.run jobs [] w with
    | complete records => exact ⟨records,rfl⟩
    | send m => simp [nativeOutput, Tree.completedRoot, completion, jobs] at eq good; simp [eq] at good
    | abort => simp [nativeOutput, Tree.completedRoot, completion, jobs] at eq good; simp [eq] at good
  apply (follows_iff _ _ _).2
  intro i hi
  exact congrArg PhaseResult.message (SubtreeWire.authentic_prefix (authentic_iff_complete.mpr done) i hi)

/-- The native contribution at a first-phase wire counts exactly the tapes
whose completed root yields the indicated index. All receiver probabilities
are in the single common factor. -/
theorem first_mass (w : Transcript) (idx : Bits (N K f (n := n))) :
    FirstPhaseRows.mass K f h A Q w (some idx) = wireMass Q [] w *
      mean (fun s => if w.length = (sched K f).firstRounds n ∧ nativeOutput K f (tree K f h A s) w = some idx
        then (1 : ℝ) else 0) := by
  unfold FirstPhaseRows.mass
  rw [← mean_sum, ← mean_mul]
  apply mean_congr
  intro s
  let t := tree K f h A s
  let sender := send (t.firstTree (image (f n))).firstOrder
  let k := (sched K f).firstRounds n
  let wp := weightedPrefix Q sender k []
  change (∑ q, if (wp q).1 = w ∧ nativeOutput K f t (wp q).1 = some idx then (wp q).2 else 0) =
    wireMass Q [] w * (if w.length = k ∧ nativeOutput K f t w = some idx then 1 else 0)
  by_cases ok : nativeOutput K f t w = some idx
  · have each q : (if (wp q).1 = w ∧ nativeOutput K f t (wp q).1 = some idx then (wp q).2 else 0) =
        (if (wp q).1 = w then (wp q).2 else 0) := by
      by_cases hw : (wp q).1 = w <;> simp [hw, ok]
    simp_rw [each]
    have mass := path_mass Q sender k [] w
    simpa [wp, ok, output_follows K f t w idx ok, sender, mul_ite] using mass
  · have zero q : ¬((wp q).1 = w ∧ nativeOutput K f t (wp q).1 = some idx) := fun e =>
      ok (e.1 ▸ e.2)
    simp [zero, ok]

end Selected
end
end OwfCommit.WireRows
