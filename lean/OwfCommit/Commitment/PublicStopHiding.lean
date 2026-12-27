import OwfCommit.Commitment.PublicStop
import OwfCommit.Commitment.SharedHiding

/-!
# Hiding under a public stopping rule

Stopping on a public prefix preserves the hiding bound when the valid prefixes are closed
under taking shorter prefixes. The receiver's view includes the pending sender message.
-/
namespace OwfCommit.PublicStop

open ClassicalInteraction SharedHiding
open scoped Classical ENNReal
noncomputable section

variable {messages : Finset Message} (Q : ReplyPolicy messages) (valid : Transcript → Bool)

private def haltPolicy : ReplyPolicy messages where
  transition t m o := if valid t then Q.transition t m o else if o = none then 1 else 0
  nonneg t m o := by
    split
    · exact Q.nonneg _ _ _
    · split <;> norm_num
  total t m := by
    by_cases h : valid t <;> simp [h, Q.total]

private def blankSuffix (test : Outcome → ℝ) (remaining : ℕ) (t : Transcript) : ℝ :=
  play Q (fun _ => []) (fun u m => test (u,some m)) remaining (fun u => test (u,none)) t

/-- The extra old pending word used to stop the comparison execution is
discarded. At every valid prefix the actual pending word is passed through. -/
private def stopTest (test : Outcome → ℝ) (rounds : ℕ) (z : Outcome) : ℝ :=
  match z.2 with
  | none => test z
  | some _ => if valid z.1 then test z else blankSuffix Q test (rounds-z.1.length) z.1

private theorem stopTest_range (test : Outcome → ℝ) (range : ∀ z, test z ∈ Set.Icc 0 1)
    (rounds : ℕ) (z : Outcome) : stopTest Q valid test rounds z ∈ Set.Icc 0 1 := by
  rcases z with ⟨t, _ |m⟩
  · exact range (t,none)
  · by_cases h : valid t
    · simpa [stopTest, h] using range (t,some m)
    · have bounded := play_range Q (fun _ => []) (fun u msg => test (u,some msg))
        (fun u => test (u,none)) (fun u msg => range (u,some msg)) (fun u => range (u,none))
        (rounds-t.length) t
      simpa [stopTest, h, blankSuffix] using bounded

variable (absorb : ∀ t u, valid t = false → valid (t ++ u) = false)

include absorb in
private theorem blank_eq (send : Transcript → Message) (test : Outcome → ℝ)
    (k : ℕ) (t : Transcript) (failed : valid t = false) :
    play Q (fun u => if valid u then send u else []) (fun u m => test (u,some m)) k
      (fun u => test (u,none)) t = blankSuffix Q test k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [blankSuffix, play, failed, Bool.false_eq_true, ite_false]
    apply Finset.sum_congr rfl
    rintro (_ | r) _
    · rfl
    · exact congrArg (Q.transition t [] (some r) * ·)
        (ih _ (absorb _ _ failed))

include absorb in
private theorem compare_play (send : Transcript → Message) (test : Outcome → ℝ) (rounds : ℕ)
    (k : ℕ) (t : Transcript) (size : t.length + k = rounds) :
    play Q (fun u => if valid u then send u else []) (fun u m => test (u,some m)) k
      (fun u => test (u,none)) t =
    play (haltPolicy Q valid) send (fun u m => stopTest Q valid test rounds (u,some m)) k
      (fun u => stopTest Q valid test rounds (u,none)) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    cases h : valid t
    · rw [blank_eq Q valid absorb send test _ t h]
      have left : rounds - t.length = k+1 := by omega
      simp [play, haltPolicy, h, stopTest, left]
    · simp only [play, h, ite_true, haltPolicy]
      apply Finset.sum_congr rfl
      rintro (_ | r) _
      · simp [stopTest, h]
      · apply congrArg (Q.transition t (send t) (some r) * ·)
        exact ih _ (by simp [List.length_append]; omega)

private theorem gap_of_bound (P : BitProtocol) (n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (bound : ClassicalTranscriptBound P n (ENNReal.ofReal ε))
    (test : Outcome → ℝ) (range : ∀ z, test z ∈ Set.Icc 0 1) :
    |mean (fun (s : Bits (P.senderCoins n)) =>
        play Q (P.send n false s) (fun t m => test (t,some m)) (P.rounds n) (fun t => test (t,none)) []) -
      mean (fun (s : Bits (P.senderCoins n)) =>
        play Q (P.send n true s) (fun t m => test (t,some m)) (P.rounds n) (fun t => test (t,none)) [])| ≤ ε := by
  let C : MatchedSimulation.Continuation P n := {
    receiver := Q.receiver
    score u := test (output u.val)
    range u := range _ }
  rw [mean_play, mean_play]
  change |C.mean false - C.mean true| ≤ ε
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp
    (C.bias_le.trans (quantumView_le_of_classical P n bound Q.receiver))

private theorem bound_of_gap (P : BitProtocol) (n : ℕ) {ε : ℝ}
    (tested : ∀ {messages : Finset Message} (Q : ReplyPolicy messages) (test : Outcome → ℝ),
      (∀ z, test z ∈ Set.Icc 0 1) →
      |mean (fun (s : Bits (P.senderCoins n)) =>
          play Q (P.send n false s) (fun t m => test (t,some m)) (P.rounds n) (fun t => test (t,none)) []) -
        mean (fun (s : Bits (P.senderCoins n)) =>
          play Q (P.send n true s) (fun t m => test (t,some m)) (P.rounds n) (fun t => test (t,none)) [])| ≤ ε) :
    ClassicalTranscriptBound P n (ENNReal.ofReal ε) := by
  intro messages Q U
  let support := terminalLabels P n Q.receiver
  let d (u : Label P n Q.receiver) := probability P Q.receiver n false u - probability P Q.receiver n true u
  let test (z : Outcome) : ℝ :=
    if ∃ u : Label P n Q.receiver, output u.val = z ∧ 0 ≤ d u then 1 else 0
  have evaluated (u : Label P n Q.receiver) : test (output u.val) = if 0 ≤ d u then 1 else 0 := by
    unfold test
    congr 1
    apply propext
    constructor
    · rintro ⟨v, hv, hd⟩
      have same : v = u := Subtype.ext (output_injective _ hv)
      exact same ▸ hd
    · exact fun h => ⟨u,rfl,h⟩
  have gap := tested Q test (by intro z; unfold test; split <;> norm_num)
  rw [mean_play, mean_play, ← Finset.sum_sub_distrib] at gap
  simp_rw [evaluated, ← sub_mul] at gap
  change |∑ u, d u * (if 0 ≤ d u then 1 else 0)| ≤ ε at gap
  have balanced : ∑ u, d u = 0 := by simp only [d, Finset.sum_sub_distrib, sum_probability, sub_self]
  have term (u : Label P n Q.receiver) :
      2 * (d u * (if 0 ≤ d u then 1 else 0)) = |d u| + d u := by
    by_cases h : 0 ≤ d u
    · simp [h, abs_of_nonneg, two_mul]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  have total : 2 * (∑ u, d u * (if 0 ≤ d u then 1 else 0)) = ∑ u, |d u| := by
    rw [Finset.mul_sum]
    simp only [term, Finset.sum_add_distrib, balanced, add_zero]
  have distance : (∑ u, |d u|) / 2 ≤ ε := by
    linarith only [le_abs_self (∑ u, d u * (if 0 ≤ d u then 1 else 0)), gap, total]
  let f (u : PublicTrace (↥messages) (P.rounds n)) :=
    |transcriptMass P n messages Q false u - transcriptMass P n messages Q true u|
  have excluded (u) (h : u ∉ support) : f u = 0 := by simp [f, Q.mass_off_support P n _ u h]
  have restricted : ∑ u ∈ U, f u ≤ ∑ u, |d u| := by
    calc
      _ = ∑ u ∈ U ∩ support, f u := by
        symm
        exact Finset.sum_subset Finset.inter_subset_left (fun u hU hu =>
          excluded u (fun h => hu (Finset.mem_inter.mpr ⟨hU,h⟩)))
      _ ≤ ∑ u ∈ support, f u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
      _ = _ := by rw [← Finset.sum_attach]; simp [support, f, d, Q.probability]
  apply ENNReal.ofReal_le_ofReal
  change (∑ u : ↥U, f u.val) / 2 ≤ ε
  have lift : (∑ u : ↥U, f u.val) = ∑ u ∈ U, f u := Finset.sum_attach U f
  rw [lift]
  exact (div_le_div_of_nonneg_right restricted (by norm_num)).trans distance

/-- Prefix-closed public stopping preserves the original classical hiding
error, including the receiver's pending sender message. -/
theorem Rule.transcriptBound (rule : Rule) (P : BitProtocol) (n : ℕ) {ε : ℝ≥0∞}
    (bound : ClassicalTranscriptBound P n ε) : ClassicalTranscriptBound (rule.protocol P) n ε := by
  have absorbing (t u : Transcript) (h : rule.valid n t = false) : rule.valid n (t ++ u) = false := by
    rw [rule.valid_append, h]
    rfl
  by_cases top : ε = ⊤
  · simp [top, ClassicalTranscriptBound]
  rw [← ENNReal.ofReal_toReal top] at bound ⊢
  apply bound_of_gap
  intro messages Q test range
  have real := gap_of_bound (haltPolicy Q (rule.valid n)) P n ENNReal.toReal_nonneg bound
    (stopTest Q (rule.valid n) test (P.rounds n)) (stopTest_range Q (rule.valid n) test range _)
  change |mean (fun (s : Bits (P.senderCoins n)) =>
      play Q (fun u => if rule.valid n u then P.send n false s u else []) (fun t m => test (t,some m))
        (P.rounds n) (fun t => test (t,none)) []) -
    mean (fun (s : Bits (P.senderCoins n)) =>
      play Q (fun u => if rule.valid n u then P.send n true s u else []) (fun t m => test (t,some m))
        (P.rounds n) (fun t => test (t,none)) [])| ≤ _
  simpa only [compare_play Q (rule.valid n) absorbing _ test (P.rounds n) (P.rounds n) [] (by simp)] using real

theorem Rule.statisticallyHiding (rule : Rule) (B : SenderSemantics) (P : BitProtocol)
    (hold : StatisticallyHiding B.execution P) : StatisticallyHiding B.execution (rule.protocol P) := by
  obtain ⟨ε,negligible,bound⟩ := hold
  refine ⟨ε,negligible,?_⟩
  intro n R
  have old : ClassicalTranscriptBound P n (ε n) :=
    (classicalTranscriptBound_iff_quantum P n (ε n)).2 (fun V => bound n V)
  exact quantumView_le_of_classical _ n (rule.transcriptBound P n old) R

end
end OwfCommit.PublicStop
