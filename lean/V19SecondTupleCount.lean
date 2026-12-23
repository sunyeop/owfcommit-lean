import V19SubtreeTupleLaw

/-! The child positions used in phase two are fixed by the public first opening. -/
namespace OwfCommit.V19SecondTupleCount

open NativeTreeProtocol NativeTape.Reader NativeSenderOpening V19PrivateStopping V19SubtreeTupleLaw V19ParentCountingLaw
open V19ParentLabels V19CausalIH
open scoped Classical ENNReal
noncomputable section
variable {m : ℕ} (width : Fin m → ℕ) (keep : Finset (Fin m))

/-- Restrict exactly the children selected from the first opening. -/
def fixedTuples (S : Fin m → Finset Message) : Finset (Tuple width) :=
  Finset.univ.filter fun tuple => ∀ i ∈ keep, List.ofFn (tuple i) ∈ S i

theorem card_le (S : Fin m → Finset Message) :
    (fixedTuples width keep S).card ≤ ∏ i, if i ∈ keep then (S i).card else 2^(width i) := by
  let field (i : Fin m) : Finset (Bits (width i)) :=
    if i ∈ keep then Finset.univ.filter (fun z => List.ofFn z ∈ S i) else Finset.univ
  have box : fixedTuples width keep S ⊆ Fintype.piFinset field := by
    intro t ht
    have required := (Finset.mem_filter.mp ht).2
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases h : i ∈ keep <;> simp [field,h,required]
  refine (Finset.card_le_card box).trans ?_
  rw [Fintype.card_piFinset]
  apply Finset.prod_le_prod
  intro i _
  by_cases h : i ∈ keep
  · simp only [field,h,ite_true]
    exact Finset.card_le_card_of_injOn List.ofFn
      (fun _ live => (Finset.mem_filter.mp live).2) (fun _ _ _ _ eq => List.ofFn_injective eq)
  · simp [field,h]

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

/-- Only the selected children need a conditional estimate. These estimates are
taken at the actual sequential entry rows, including previous measurements. -/
theorem mean_le (jobs : Fin m → Jobs) (observe : Fin m → Row D → Finset Message)
    (cap : Fin m → ℝ≥0∞) (j : ℕ) (p : Option (Row D))
    (localMean : ∀ i ∈ keep, ∀ x, some x ∈ (freshJobs D R n (beforeChild jobs i) j p).support →
      expect (freshJobs D R n (jobs i) (j+clock (beforeChild jobs i)) (some x))
        (fun o => o.elim 0 (fun y => ((observe i y).card : ℝ≥0∞))) ≤ cap i)
    (retains : ∀ i ∈ keep, ∀ mid last,
      some mid ∈ (freshJobs D R n (throughChild jobs i) j p).support →
      some last ∈ (freshJobs D R n (afterChild jobs i) (j+clock (throughChild jobs i)) (some mid)).support →
        observe i mid = observe i last) :
    expect (freshJobs D R n (List.ofFn jobs).flatten j p)
      (fun o => o.elim 0 fun last => ((fixedTuples width keep (fun i => observe i last)).card : ℝ≥0∞)) ≤
      ∏ i, if i ∈ keep then cap i else (2 : ℝ≥0∞)^(width i) := by
  let read (i : Fin m) (x : Row D) := if i ∈ keep then observe i x else ∅
  let reward (S : Fin m → Finset Message) := ((fixedTuples width keep S).card : ℝ≥0∞)
  have eq (last : Row D) : fixedTuples width keep (fun i => observe i last) =
      fixedTuples width keep (fun i => read i last) := by
    ext t
    simp only [fixedTuples,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor <;> intro all i hi <;> simpa only [read,hi,ite_true] using all i hi
  have status : (fun o : Option (Row D) => o.elim (0 : ℝ≥0∞)
      (fun last => ((fixedTuples width keep (fun i => observe i last)).card : ℝ≥0∞))) =
      (fun o => o.elim 0 (fun last => reward (fun i => read i last))) := by
    funext o
    cases o with
    | none => rfl
    | some last => exact congrArg (fun S : Finset (Tuple width) => (S.card : ℝ≥0∞)) (eq last)
  rw [status,← expect_record_eq D R n jobs read j p reward (by
    intro i mid last atMid atEnd
    by_cases h : i ∈ keep
    · simpa only [read,h,ite_true] using retains i h mid last atMid atEnd
    · simp [read,h])]
  have cond : Conditional D R n jobs read cap j p := by
    apply conditional_of_prefix
    intro i x reached
    by_cases h : i ∈ keep
    · simpa [read,h] using localMean i h x reached
    · have empty (o : Option (Row D)) : o.elim (0 : ℝ≥0∞) (fun y => ((read i y).card : ℝ≥0∞)) = 0 := by
        cases o <;> simp [read,h]
      simp_rw [empty]
      rw [expect_const]
      exact zero_le
  let free (i : Fin m) := decide (i ∉ keep)
  have bounded := record_product_le D R n jobs read cap (fun i => (2 : ℝ≥0∞)^(width i)) free j p cond
  refine le_trans ?_ (bounded.trans_eq ?_)
  · apply ENNReal.tsum_le_tsum
    intro o
    apply mul_le_mul_of_nonneg_left _ zero_le
    rcases o with _ | ⟨x,S⟩
    · exact le_rfl
    · change ((fixedTuples width keep S).card : ℝ≥0∞) ≤ _
      have lower : ((fixedTuples width keep S).card : ℝ≥0∞) ≤
          ((∏ i, if i ∈ keep then (S i).card else 2^(width i) : ℕ) : ℝ≥0∞) := by
        exact_mod_cast card_le width keep S
      apply lower.trans_eq
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ keep <;> simp [free,h]
  · apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ keep <;> simp [free,h]

end
end OwfCommit.V19SecondTupleCount
