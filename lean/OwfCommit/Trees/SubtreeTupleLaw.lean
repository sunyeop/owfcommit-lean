import OwfCommit.Binding.SecondPhase.ParentCountingLaw
import OwfCommit.Trees.ParentLabels
import OwfCommit.Commitment.MaskCandidates

/-! Conditional tuple moments along the actual fresh parent job blocks. -/
namespace OwfCommit.SubtreeTupleLaw

open NativeTape.Reader NativeTreeProtocol NativeSenderOpening PrivateStopping
open ParentCountingLaw ParentLabels CausalIH
open scoped Classical ENNReal
noncomputable section

section Blocks

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

private theorem step_none (j : ℕ) (word : Message) :
    step D R n j word none = PMF.pure none := rfl

private theorem freshRows_none (m k position j : ℕ) :
    freshRows D R n m k position j none = PMF.pure none := by
  induction m generalizing position j with
  | zero => rfl
  | succ m ih => simp [freshRows, step_none, ih]

theorem freshJobs_none (jobs : Jobs) (j : ℕ) :
    freshJobs D R n jobs j none = PMF.pure none := by
  induction jobs generalizing j with
  | nil => rfl
  | cons job jobs ih =>
    rcases job with ⟨id,N⟩
    simp [freshJobs, freshRows_none, ih]

/-- Read each child's list at the end of its own block. The state on the
successful branch is the original row, including its control and posterior. -/
def record : {m : ℕ} → (Fin m → Jobs) → (Fin m → Row D → Finset Message) →
    ℕ → Option (Row D) → PMF (Option (Row D × (Fin m → Finset Message)))
  | 0, _, _, _, p => PMF.pure (p.map fun row => (row, Fin.elim0))
  | _+1, jobs, observe, j, p => (freshJobs D R n (jobs 0) j p).bind fun
    | none => PMF.pure none
    | some mid => (record (jobs ∘ Fin.succ) (observe ∘ Fin.succ) (j+clock (jobs 0)) (some mid)).map
        (Option.map fun (last,tail) => (last,Fin.cons (observe 0 mid) tail))

theorem record_row {m : ℕ} (jobs : Fin m → Jobs) (observe : Fin m → Row D → Finset Message)
    (j : ℕ) (p : Option (Row D)) :
    (record D R n jobs observe j p).map (Option.map Prod.fst) =
      freshJobs D R n (List.ofFn jobs).flatten j p := by
  induction m generalizing j p with
  | zero =>
    cases p <;> simp [record, freshJobs, PMF.pure_map]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, freshJobs_append]
    simp only [record, PMF.map_bind]
    congr 1
    funext mid
    rcases mid with _ | mid
    · simp [freshJobs_none, PMF.pure_map]
    · rw [PMF.map_comp]
      have tag : (Option.map Prod.fst ∘
          Option.map (fun x : Row D × (Fin m → Finset Message) =>
            (x.1, @Fin.cons m (fun _ => Finset Message) (observe 0 mid) x.2))) = Option.map Prod.fst := by
        funext x
        cases x <;> rfl
      rw [tag]
      exact ih (jobs ∘ Fin.succ) (observe ∘ Fin.succ) (j+clock (jobs 0)) (some mid)

def beforeChild {m : ℕ} (jobs : Fin m → Jobs) (i : Fin m) : Jobs :=
  ((List.ofFn jobs).take i.val).flatten

def throughChild {m : ℕ} (jobs : Fin m → Jobs) (i : Fin m) : Jobs :=
  ((List.ofFn jobs).take (i.val+1)).flatten

def afterChild {m : ℕ} (jobs : Fin m → Jobs) (i : Fin m) : Jobs :=
  ((List.ofFn jobs).drop (i.val+1)).flatten

theorem child_cut {m : ℕ} (jobs : Fin m → Jobs) (i : Fin m) :
    throughChild jobs i ++ afterChild jobs i = (List.ofFn jobs).flatten := by
  rw [throughChild, afterChild, ← List.flatten_append, List.take_append_drop]

theorem throughChild_eq {m : ℕ} (jobs : Fin m → Jobs) (i : Fin m) :
    throughChild jobs i = beforeChild jobs i ++ jobs i := by
  rw [throughChild, beforeChild, List.take_succ_eq_append_getElem (by simp),
    List.flatten_append, List.getElem_ofFn]
  simp

private theorem clock_append (a b : Jobs) : clock (a++b) = clock a + clock b := by
  simp [clock]

/-- Every recorded child list has an actual endpoint on the same execution.
Both sides of the cut are the native kernels at their original clocks. -/
theorem record_child_endpoint {m : ℕ} (jobs : Fin m → Jobs) (observe : Fin m → Row D → Finset Message)
    (j : ℕ) (p : Option (Row D)) {last : Row D} {lists : Fin m → Finset Message}
    (seen : some (last,lists) ∈ (record D R n jobs observe j p).support) (i : Fin m) :
    ∃ mid : Row D, lists i = observe i mid ∧
      some mid ∈ (freshJobs D R n (throughChild jobs i) j p).support ∧
      some last ∈ (freshJobs D R n (afterChild jobs i) (j+clock (throughChild jobs i)) (some mid)).support := by
  induction m generalizing j p with
  | zero => exact i.elim0
  | succ m ih =>
    rw [record, PMF.mem_support_bind_iff] at seen
    obtain ⟨mid,reached,rest⟩ := seen
    rcases mid with _ | mid
    · simp at rest
    · rw [PMF.mem_support_map_iff] at rest
      obtain ⟨endRow,tail_seen,tag⟩ := rest
      rcases endRow with _ | ⟨finish,tail⟩
      · cases tag
      · cases tag
        refine Fin.cases ?_ (fun i => ?_) i
        · refine ⟨mid, rfl, ?_, ?_⟩
          · simpa [throughChild, beforeChild, throughChild_eq] using reached
          · have remain : some last ∈ ((record D R n (jobs ∘ Fin.succ) (observe ∘ Fin.succ)
                (j+clock (jobs 0)) (some mid)).map (Option.map Prod.fst)).support :=
              (PMF.mem_support_map_iff _ _ _).mpr ⟨some (last,tail),tail_seen,rfl⟩
            rw [record_row] at remain
            simpa [afterChild, throughChild_eq, beforeChild, List.ofFn_succ, Function.comp_def] using remain
        · obtain ⟨o,same,reached_tail,later⟩ := ih (jobs ∘ Fin.succ) (observe ∘ Fin.succ)
            (j+clock (jobs 0)) (some mid) tail_seen i
          have through : throughChild jobs i.succ = jobs 0 ++ throughChild (jobs ∘ Fin.succ) i := by
            simp [throughChild, List.ofFn_succ, Fin.val_succ, Function.comp_def]
          have after : afterChild jobs i.succ = afterChild (jobs ∘ Fin.succ) i := by
            simp [afterChild, List.ofFn_succ, Fin.val_succ, Function.comp_def]
          refine ⟨o, same, ?_, ?_⟩
          · rw [through, freshJobs_append, PMF.mem_support_bind_iff]
            exact ⟨some mid,reached,reached_tail⟩
          · simpa only [through, after, clock_append, ← Nat.add_assoc] using later

/-- Conditional bounds are required only after prefixes in the support of
this execution. At each child the mean uses that child's full fresh job law. -/
def Conditional : {m : ℕ} → (Fin m → Jobs) → (Fin m → Row D → Finset Message) →
    (Fin m → ℝ≥0∞) → ℕ → Option (Row D) → Prop
  | 0, _, _, _, _, _ => True
  | _+1, jobs, observe, bound, j, p =>
      expect (freshJobs D R n (jobs 0) j p) (fun x => x.elim 0 (fun y => (observe 0 y).card)) ≤ bound 0 ∧
      ∀ mid, some mid ∈ (freshJobs D R n (jobs 0) j p).support →
        Conditional (jobs ∘ Fin.succ) (observe ∘ Fin.succ) (bound ∘ Fin.succ)
          (j+clock (jobs 0)) (some mid)

/-- It suffices to give the mean at each actually reached pre-child row.
Aborted prefixes have zero mean by absorption. -/
theorem conditional_of_prefix {m : ℕ} (jobs : Fin m → Jobs) (observe : Fin m → Row D → Finset Message)
    (bound : Fin m → ℝ≥0∞) (j : ℕ) (p : Option (Row D))
    (localMean : ∀ i x, some x ∈ (freshJobs D R n (beforeChild jobs i) j p).support →
      expect (freshJobs D R n (jobs i) (j+clock (beforeChild jobs i)) (some x))
        (fun o => o.elim 0 (fun y => ((observe i y).card : ℝ≥0∞))) ≤ bound i) :
    Conditional D R n jobs observe bound j p := by
  induction m generalizing j p with
  | zero => trivial
  | succ m ih =>
    rw [Conditional]
    constructor
    · rcases p with _ | p
      · simp [freshJobs_none]
      · have h := localMean 0 p (by simp [beforeChild, freshJobs])
        simpa [beforeChild, clock] using h
    · intro x reached
      apply ih
      intro i o live
      have split : beforeChild jobs i.succ = jobs 0 ++ beforeChild (jobs ∘ Fin.succ) i := by
        simp [beforeChild, List.ofFn_succ, Fin.val_succ, Function.comp_def]
      have total : some o ∈ (freshJobs D R n (beforeChild jobs i.succ) j p).support := by
        rw [split, freshJobs_append, PMF.mem_support_bind_iff]
        exact ⟨some x,reached,live⟩
      simpa [split, clock_append, ← Nat.add_assoc] using localMean i.succ o total

private theorem expect_mono_support {X : Type} (μ : PMF X) {f g : X → ℝ≥0∞}
    (le : ∀ x ∈ μ.support, f x ≤ g x) : expect μ f ≤ expect μ g := by
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases live : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (le x live) zero_le
  · have h : μ x = 0 := by simpa [PMF.mem_support_iff] using live
    simp [h]

private theorem expect_mul_left {X : Type} (μ : PMF X) (a : ℝ≥0∞) (f : X → ℝ≥0∞) :
    expect μ (fun x => a * f x) = a * expect μ f := by
  unfold expect
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => by dsimp only; ac_rfl

/-- An immutable child read can be evaluated directly on the final native
row of the block instead of on the extra bookkeeping record. -/
theorem expect_record_eq {m : ℕ} (jobs : Fin m → Jobs) (observe : Fin m → Row D → Finset Message)
    (j : ℕ) (p : Option (Row D)) (score : (Fin m → Finset Message) → ℝ≥0∞)
    (retains : ∀ i mid last,
      some mid ∈ (freshJobs D R n (throughChild jobs i) j p).support →
      some last ∈ (freshJobs D R n (afterChild jobs i) (j+clock (throughChild jobs i)) (some mid)).support →
      observe i mid = observe i last) :
    expect (record D R n jobs observe j p) (fun o => o.elim 0 fun x => score x.2) =
      expect (freshJobs D R n (List.ofFn jobs).flatten j p)
        (fun o => o.elim 0 fun last => score (fun i => observe i last)) := by
  rw [← record_row D R n jobs observe, expect_map]
  have same (row) (live : row ∈ (record D R n jobs observe j p).support) :
      row.elim 0 (fun x => score x.2) = (row.map Prod.fst).elim 0 (fun last => score (fun i => observe i last)) := by
    rcases row with _ | ⟨last,lists⟩
    · rfl
    · change score lists = score (fun i => observe i last)
      apply congrArg score
      funext i
      obtain ⟨mid,exactly,seen,remaining⟩ := record_child_endpoint D R n jobs observe j p live i
      exact exactly.trans (retains i mid last seen remaining)
  exact le_antisymm (expect_mono_support _ fun x h => (same x h).le)
    (expect_mono_support _ fun x h => (same x h).ge)

/-- Previous factors are fixed when the next child starts. Every selected
index may use its own conditional bound, including the source bound of one. -/
theorem record_product_le {m : ℕ} (jobs : Fin m → Jobs) (observe : Fin m → Row D → Finset Message)
    (bound full : Fin m → ℝ≥0∞) (free : Fin m → Bool) (j : ℕ) (p : Option (Row D))
    (conditional : Conditional D R n jobs observe bound j p) :
    expect (record D R n jobs observe j p) (fun o => o.elim 0 fun x =>
        ∏ i, if free i then full i else ((x.2 i).card : ℝ≥0∞)) ≤
      ∏ i, if free i then full i else bound i := by
  induction m generalizing j p with
  | zero =>
    cases p <;> simp [record]
  | succ m ih =>
    let tailBound : ℝ≥0∞ := ∏ i : Fin m, if free i.succ then full i.succ else bound i.succ
    let headScore : Option (Row D) → ℝ≥0∞ := fun o =>
      o.elim 0 fun x => if free 0 then full 0 else ((observe 0 x).card : ℝ≥0∞)
    let headLaw := freshJobs D R n (jobs 0) j p
    change (expect headLaw (fun o => o.elim 0 (fun x => ((observe 0 x).card : ℝ≥0∞))) ≤ bound 0 ∧ _) at conditional
    have head_le : expect headLaw headScore ≤ (if free 0 then full 0 else bound 0) := by
      cases h : free 0 with
      | false => simpa [headScore, h] using conditional.1
      | true =>
        have le : expect headLaw headScore ≤ full 0 := by
          apply expect_le_const
          rintro (_ | row) <;> simp [headScore, h]
        simpa [h] using le
    rw [record, expect_bind, Fin.prod_univ_succ]
    change expect headLaw _ ≤ _ * tailBound
    calc
      _ ≤ expect headLaw (fun o => headScore o * tailBound) := by
        apply expect_mono_support
        intro o live
        rcases o with _ | o
        · simp [headScore]
        · rw [expect_map]
          let tailScore : Option (Row D × (Fin m → Finset Message)) → ℝ≥0∞ :=
            fun out => out.elim 0 fun x => ∏ i : Fin m,
              if free i.succ then full i.succ else ((x.2 i).card : ℝ≥0∞)
          have tag_score (out : Option (Row D × (Fin m → Finset Message))) :
              ((out.map fun (last,tail) => (last,@Fin.cons m (fun _ => Finset Message) (observe 0 o) tail)).elim 0 fun x =>
                ∏ i, if free i then full i else ((x.2 i).card : ℝ≥0∞)) = headScore (some o) * tailScore out := by
            cases out with
            | none => simp [tailScore]
            | some x => simp [headScore, tailScore, Fin.prod_univ_succ]
          simp_rw [tag_score, expect_mul_left]
          exact mul_le_mul_of_nonneg_left (ih (jobs ∘ Fin.succ) (observe ∘ Fin.succ) (bound ∘ Fin.succ)
            (full ∘ Fin.succ) (free ∘ Fin.succ) (j+clock (jobs 0)) (some o) (conditional.2 o live)) zero_le
      _ = expect headLaw headScore * tailBound := by
        unfold expect
        simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
      _ ≤ _ := mul_le_mul_of_nonneg_right head_le zero_le

/-- Child subtrees occupy contiguous postorder blocks, followed by one
parent job. Reading the child lists changes no branch of the execution. -/
theorem parent_jobs {m : ℕ} (id : ℕ) (N N' : NativeHonestTree.NodeSpec) (children : Fin m → NativeHonestTree.Shape)
    (observe : Fin m → Row D → Finset Message) (j : ℕ) (p : Option (Row D)) :
    freshJobs D R n (firstParents (.parent id N N' m children)) j p =
      (record D R n (fun i => firstParents (children i)) observe j p).bind (fun out =>
        freshJobs D R n [(id,N)] (j+clock (List.ofFn fun i => firstParents (children i)).flatten)
          (out.map Prod.fst)) := by
  rw [firstParents, freshJobs_append, ← record_row D R n _ observe, PMF.bind_map]
  rfl

end Blocks

section Tuples

open ClassicalInteraction

variable {m : ℕ} (width : Fin m → ℕ)

private def field (S : Fin m → Finset Message) (U : Finset (Fin m)) (i : Fin m) :
    Finset (Bits (width i)) :=
  if i ∈ U then Finset.univ else Finset.univ.filter (fun word => List.ofFn word ∈ S i)

theorem thresholdTuples_card_le (S : Fin m → Finset Message) (v : ℕ) (hv : v ≤ m) :
    (thresholdTuples width v S).card ≤ ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard v,
      ∏ i, if i ∈ U then 2^(width i) else (S i).card := by
  let choices := (Finset.univ : Finset (Fin m)).powersetCard v
  let box (U : Finset (Fin m)) := Fintype.piFinset (field width S U)
  have covers : thresholdTuples width v S ⊆ choices.biUnion box := by
    intro t ht
    let missing := (Finset.univ : Finset (Fin m)).filter (fun i => List.ofFn (t i) ∉ S i)
    have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i => List.ofFn (t i) ∈ S i)
    have hm : m ≤ (Finset.univ.filter fun i => List.ofFn (t i) ∈ S i).card + v :=
      (Finset.mem_filter.mp ht).2
    have hm' : missing.card ≤ v := by
      simp only [Finset.card_univ, Fintype.card_fin] at total
      change (Finset.univ.filter fun i => List.ofFn (t i) ∈ S i).card + missing.card = m at total
      omega
    obtain ⟨U,hmU,hU,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ missing) hm' (by simpa using hv)
    apply Finset.mem_biUnion.mpr
    refine ⟨U,Finset.mem_powersetCard.mpr ⟨hU,hc⟩,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ U
    · simp [field,hi]
    · have known : List.ofFn (t i) ∈ S i := by
        by_contra h
        exact hi (hmU (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
      simp [field,hi,known]
  apply (Finset.card_le_card covers).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro U _
  rw [show (box U).card = _ from Fintype.card_piFinset _]
  apply Finset.prod_le_prod
  intro i _
  by_cases hi : i ∈ U
  · simp [field,hi]
  · simp only [field,hi,ite_false]
    exact Finset.card_le_card_of_injOn List.ofFn
      (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ _ _ eq => List.ofFn_injective eq)

private theorem expect_finsetSum {X I : Type} (μ : PMF X) (s : Finset I)
    (f : I → X → ℝ≥0∞) :
    expect μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect μ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    unfold expect at ih ⊢
    simp only [mul_add, ENNReal.tsum_add]
    rw [ih]

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

/-- The threshold tuple count keeps its actual heterogeneous field widths.
Only the selected non-free children contribute their conditional means. -/
theorem record_threshold_le (jobs : Fin m → Jobs) (observe : Fin m → Row D → Finset Message)
    (bound : Fin m → ℝ≥0∞) (v : ℕ) (hv : v ≤ m) (j : ℕ) (p : Option (Row D))
    (conditional : Conditional D R n jobs observe bound j p) :
    expect (record D R n jobs observe j p)
      (fun x => x.elim 0 fun y => ((thresholdTuples width v y.2).card : ℝ≥0∞)) ≤
      ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard v,
        ∏ i, if i ∈ U then (2 : ℝ≥0∞)^(width i) else bound i := by
  let choices := (Finset.univ : Finset (Fin m)).powersetCard v
  let contribution (U : Finset (Fin m)) (x : Option (Row D × (Fin m → Finset Message))) : ℝ≥0∞ :=
    x.elim 0 fun y => ∏ i, if i ∈ U then (2 : ℝ≥0∞)^(width i) else (y.2 i).card
  calc
    _ ≤ expect (record D R n jobs observe j p) (fun x => ∑ U ∈ choices, contribution U x) := by
      apply expect_mono
      rintro (_ | y)
      · simp [contribution]
      · have h : ((thresholdTuples width v y.2).card : ℝ≥0∞) ≤
            ↑(∑ U ∈ choices, ∏ i, if i ∈ U then 2^(width i) else (y.2 i).card : ℕ) := by
          exact_mod_cast thresholdTuples_card_le width y.2 v hv
        simpa [contribution, Nat.cast_ite] using h
    _ = ∑ U ∈ choices, expect (record D R n jobs observe j p) (contribution U) := expect_finsetSum _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro U _
      simpa only [contribution, decide_eq_true_eq] using record_product_le D R n jobs observe bound
        (fun i => (2 : ℝ≥0∞)^(width i)) (fun i => decide (i ∈ U)) j p conditional

private theorem uniform_caps (v k : ℕ) :
    (∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard v,
      ∏ i, if i ∈ U then (2 : ℝ≥0∞)^k else 32) =
    (m.choose v : ℝ≥0∞) * ((32 : ℝ≥0∞)^(m-v) * (2 : ℝ≥0∞)^(v*k)) := by
  calc
    _ = ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard v,
        ((32 : ℝ≥0∞)^(m-v) * (2 : ℝ≥0∞)^(v*k)) := by
      apply Finset.sum_congr rfl
      intro U member
      have size : U.card = v := (Finset.mem_powersetCard.mp member).2
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
        Finset.prod_const, ← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (Finset.subset_univ U)]
      simp only [Finset.card_univ, Fintype.card_fin, size, ← pow_mul, Nat.mul_comm k v, mul_comm]
    _ = _ := by simp [nsmul_eq_mul]

theorem record_threshold_uniform_le (jobs : Fin m → Jobs) (observe : Fin m → Row D → Finset Message)
    (v : ℕ) (hv : v ≤ m) (k j : ℕ) (p : Option (Row D))
    (conditional : Conditional D R n jobs observe (fun _ => 32) j p) :
    expect (record D R n jobs observe j p)
      (fun x => x.elim 0 fun y => ((thresholdTuples (fun _ => k) v y.2).card : ℝ≥0∞)) ≤
      (m.choose v : ℝ≥0∞) * ((32 : ℝ≥0∞)^(m-v) * (2 : ℝ≥0∞)^(v*k)) :=
  (record_threshold_le (fun _ => k) D R n jobs observe (fun _ => 32) v hv j p conditional).trans_eq
    (uniform_caps v k)

end Tuples

open NativeHonestTree TreeCandidates

section Extension

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

theorem step_extension (j : ℕ) (word : Message) {p : Option (Row D)} {q : Row D}
    (seen : some q ∈ (step D R n j word p).support) :
    ∃ x tail, p = some x ∧ q.transcript = x.transcript ++ tail ∧ q.memory = x.memory ∧ tail.length = 1 := by
  cases p with
  | none => simp [step] at seen
  | some p =>
    obtain ⟨out,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases out with _ | ⟨m,c,s⟩
    · cases read
    · let reply := if R.valid n p.transcript && R.senderOK n p.transcript m then word else []
      let next := p.transcript ++ [(m,reply)]
      change (if R.valid n next then some (⟨next,c,s,p.memory⟩ : Row D) else none) = some q at read
      by_cases valid : R.valid n next = true
      · rw [ite_eq_left valid] at read
        obtain rfl := Option.some.inj read
        exact ⟨p,[(m,reply)],rfl,rfl,rfl,rfl⟩
      · rw [ite_eq_right valid] at read
        contradiction

theorem drive_extension (j : ℕ) (words : List Message) {p : Option (Row D)} {q : Row D}
    (seen : some q ∈ (drive D R n j words p).support) :
    ∃ x tail, p = some x ∧ q.transcript = x.transcript ++ tail ∧ q.memory = x.memory ∧
      tail.length = words.length := by
  induction words generalizing j p with
  | nil =>
    have same : some q = p := by simpa [drive] using seen
    exact ⟨q,[],same.symm,by simp,rfl,rfl⟩
  | cons word words ih =>
    obtain ⟨mid,before,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    obtain ⟨z,tail,eq,app,mem,len⟩ := ih (j+1) after
    rw [eq] at before
    obtain ⟨x,early,eq',app',mem',len'⟩ := step_extension D R n j word before
    refine ⟨x,early++tail,eq',by rw [app,app',List.append_assoc],mem.trans mem',?_⟩
    rw [List.length_append,len,len',List.length_cons,Nat.add_comm]

theorem freshJobs_extension (jobs : Jobs) (j : ℕ) {p : Option (Row D)} {q : Row D}
    (seen : some q ∈ (freshJobs D R n jobs j p).support) :
    ∃ x tail, p = some x ∧ q.transcript = x.transcript ++ tail ∧ q.memory = x.memory ∧
      tail.length = clock jobs := by
  rw [← freshJobs_eq] at seen
  obtain ⟨words,used,sent⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  simpa only [ParentJobCoins.wordLaw_length jobs used] using drive_extension D R n j words sent

end Extension

section Reading

private def sliced : Jobs → Transcript → List (ℕ × Option Transcript)
  | [], _ => []
  | (id,N) :: rest, t =>
    (id,compress (t.take N.rounds)) :: sliced rest (t.drop N.rounds)

private theorem nodeWire_sliced (layout : Shape) (t : Transcript) (id : ℕ) :
    nodeWire layout t id =
      ((sliced (firstSources layout ++ firstParents layout) t).find? (fun pair => pair.1 == id)).bind Prod.snd := by
  unfold nodeWire
  congr 2
  generalize firstSources layout ++ firstParents layout = jobs
  induction jobs generalizing t with
  | nil => rfl
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    change (id, compress (t.take N.rounds)) :: _ = (id, compress (t.take N.rounds)) :: _
    congr 1
    exact ih _

private theorem sliced_append (a b : Jobs) (t : Transcript) :
    sliced (a++b) t = sliced a t ++ sliced b (t.drop (clock a)) := by
  induction a generalizing t with
  | nil => rfl
  | cons pair a ih =>
    obtain ⟨id,N⟩ := pair
    simp only [List.cons_append,sliced,ih,List.drop_drop,clock,List.map_cons,List.sum_cons]

private theorem sliced_stable (jobs : Jobs) (t tail : Transcript) (done : clock jobs ≤ t.length) :
    sliced jobs (t++tail) = sliced jobs t := by
  induction jobs generalizing t with
  | nil => rfl
  | cons j jobs ih =>
    obtain ⟨id,N⟩ := j
    change N.rounds + clock jobs ≤ t.length at done
    have head : N.rounds ≤ t.length := by omega
    have rest : clock jobs ≤ (t.drop N.rounds).length := by rw [List.length_drop]; omega
    simp only [sliced, List.take_append_of_le_length head, List.drop_append,
      Nat.sub_eq_zero_of_le head,List.drop_zero,ih _ rest]

private theorem sliced_ids (a : Jobs) (t : Transcript) : (sliced a t).map Prod.fst = a.map Prod.fst := by
  induction a generalizing t with
  | nil => rfl
  | cons pair a ih =>
    obtain ⟨id,N⟩ := pair
    simp only [sliced,List.map_cons,ih]

/-- Completed jobs are read from the existing transcript prefix only. -/
theorem nodeWire_append (layout : Shape) (prior later : Jobs)
    (schedule : firstSources layout ++ firstParents layout = prior ++ later)
    (t future : Transcript) (done : clock prior ≤ t.length)
    {id : ℕ} (belongs : id ∈ prior.map Prod.fst) :
    nodeWire layout (t++future) id = nodeWire layout t id := by
  simp only [nodeWire_sliced,schedule,sliced_append,List.find?_append,sliced_stable _ _ _ done]
  have front : id ∈ (sliced prior t).map Prod.fst := by rw [sliced_ids]; exact belongs
  obtain ⟨entry,member,same⟩ := List.mem_map.mp front
  cases h : (sliced prior t).find? (fun x => x.1 == id) with
  | none =>
    have missing := List.find?_eq_none.mp h entry member
    simp [same] at missing
  | some result => rfl

theorem child_candidates_append (H : HonestOpening.Primitives) (layout child : Shape)
    (path : List ℕ) (outside : List ℕ → ℕ) (saved : ℕ → Finset Message)
    (prior later : Jobs) (schedule : firstSources layout ++ firstParents layout = prior ++ later)
    (complete : ∀ id ∈ child.ids, id ∈ prior.map Prod.fst)
    (t tail : Transcript) (done : clock prior ≤ t.length) :
    candidates H (nodeWire layout (t++tail)) outside saved child path =
      candidates H (nodeWire layout t) outside saved child path := by
  apply wireCongr H outside saved
  intro id member
  exact nodeWire_append layout prior later schedule t tail done (complete id member)

end Reading

section Concrete

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

theorem child_candidates_freshJobs (H : HonestOpening.Primitives) (layout child : Shape)
    (path : List ℕ) (outside : List ℕ → ℕ)
    (saved : Transcript → D.Memory → ℕ → Finset Message)
    (prior later : Jobs) (schedule : firstSources layout ++ firstParents layout = prior ++ later)
    (complete : ∀ id ∈ child.ids, id ∈ prior.map Prod.fst)
    (offset : ℕ) {p q : Row D}
    (done : offset + clock prior ≤ p.transcript.length)
    (saved_append : ∀ tail, saved (p.transcript++tail) p.memory = saved p.transcript p.memory)
    (more : Jobs) (j : ℕ) (seen : some q ∈ (freshJobs D R n more j (some p)).support) :
    candidates H (nodeWire layout (q.transcript.drop offset)) outside (saved q.transcript q.memory) child path =
      candidates H (nodeWire layout (p.transcript.drop offset)) outside (saved p.transcript p.memory) child path := by
  obtain ⟨x,tail,start,extend,mem,_⟩ := freshJobs_extension D R n more j seen
  obtain rfl := Option.some.inj start
  have past : offset ≤ p.transcript.length := by omega
  have clocked : clock prior ≤ (p.transcript.drop offset).length := by rw [List.length_drop]; omega
  rw [extend,mem,saved_append tail,List.drop_append,Nat.sub_eq_zero_of_le past,List.drop_zero]
  exact child_candidates_append H layout child path outside _ prior later schedule complete _ _ clocked

end Concrete

section JobCoverage

private theorem mem_child_job {m id : ℕ} (parts : Fin m → Jobs) :
    id ∈ (List.ofFn parts).flatten.map Prod.fst ↔ ∃ j, id ∈ (parts j).map Prod.fst := by
  constructor
  · intro h
    obtain ⟨job,has,rfl⟩ := List.mem_map.mp h
    obtain ⟨block,blocks,belongs⟩ := List.mem_flatten.mp has
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp blocks
    exact ⟨j,List.mem_map.mpr ⟨job,belongs,rfl⟩⟩
  · rintro ⟨j,h⟩
    obtain ⟨job,has,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨job,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,has⟩,rfl⟩

private theorem mem_child_id {m id : ℕ} (parts : Fin m → List ℕ) :
    id ∈ (List.ofFn parts).flatten ↔ ∃ j, id ∈ parts j := by
  constructor
  · intro h
    obtain ⟨block,blocks,belongs⟩ := List.mem_flatten.mp h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp blocks
    exact ⟨j,belongs⟩
  · rintro ⟨j,h⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩

theorem id_in_firstJobs (layout : Shape) (id : ℕ) :
    id ∈ layout.ids ↔ id ∈ (firstSources layout ++ firstParents layout).map Prod.fst := by
  induction layout with
  | source id p q => simp [Shape.ids,firstSources,firstParents]
  | parent own p q m children ih =>
    simp only [Shape.ids, firstSources, firstParents,List.mem_cons,List.map_append,List.mem_append,
      List.map_cons,List.map_nil,List.not_mem_nil,or_false,mem_child_job,mem_child_id] at *
    constructor
    · rintro (rfl | ⟨j,h⟩)
      · exact Or.inr (Or.inr rfl)
      · rcases (ih j).mp h with src | par
        · exact Or.inl ⟨j,src⟩
        · exact Or.inr (Or.inl ⟨j,par⟩)
    · rintro (⟨j,src⟩ | ⟨j,par⟩ | rfl)
      · exact Or.inr ⟨j,(ih j).mpr (Or.inl src)⟩
      · exact Or.inr ⟨j,(ih j).mpr (Or.inr par)⟩
      · exact Or.inl rfl

theorem child_id_in_completed {m root : ℕ} (N N' : NodeSpec) (children : Fin m → Shape)
    (j : Fin m) (before : Jobs) {id : ℕ} (belongs : id ∈ (children j).ids) :
    id ∈ ((firstSources (.parent root N N' m children) ++ before) ++ firstParents (children j)).map Prod.fst := by
  have h := (id_in_firstJobs (children j) id).mp belongs
  rw [List.map_append,List.mem_append] at h
  simp only [List.map_append,List.mem_append,firstSources,mem_child_job]
  rcases h with hs | hp
  · exact Or.inl (Or.inl ⟨j,hs⟩)
  · exact Or.inr hp

end JobCoverage

section Native

open TwoPhaseCommitment

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule K f).copies.count n))
    {C : Circuit} (D : Recording C) (R : PublicStop.Rule)

private abbrev layout := SourceCompletion.shape K f n normal i
private abbrev offset := i.val * (ProtocolGrid.schedule K f).copies.span n

variable {T sites padded estimates seeds indices fingerprints : ℕ}

/-- The actual raw log and its public heavy table remain fixed after the
source block, and the terminal child candidate read is the endpoint read. -/
theorem native_child_candidates_freshJobs (slack : ℕ)
    (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (raw : D.Memory → RawSource.Raw T padded estimates seeds indices fingerprints)
    (child : Shape) (path : List ℕ)
    (prior later : Jobs) (partition : firstParents (layout K f n normal i) = prior ++ later)
    (complete : ∀ id ∈ child.ids, id ∈ (firstSources (layout K f n normal i) ++ prior).map Prod.fst)
    {p q : Row D} (done : SourceCompletion.boundary K f n normal i + clock prior ≤ p.transcript.length)
    (more : Jobs) (j : ℕ) (seen : some q ∈ (freshJobs D R n more j (some p)).support) :
    candidates ((ProtocolGrid.schedule K f).primitives n)
        (nodeWire (layout K f n normal i) (q.transcript.drop (offset K f n i)))
        (TreeCandidates.allowed K f n normal i)
        (MaskCandidates.saved (sites := sites) K f n normal i slack fingerprint q.transcript (raw q.memory)) child path =
      candidates ((ProtocolGrid.schedule K f).primitives n)
        (nodeWire (layout K f n normal i) (p.transcript.drop (offset K f n i)))
        (TreeCandidates.allowed K f n normal i)
        (MaskCandidates.saved (sites := sites) K f n normal i slack fingerprint p.transcript (raw p.memory)) child path := by
  have scheduled : firstSources (layout K f n normal i) ++ firstParents (layout K f n normal i) =
      (firstSources (layout K f n normal i) ++ prior) ++ later := by
    rw [partition,List.append_assoc]
  have clocked : offset K f n i + clock (firstSources (layout K f n normal i) ++ prior) ≤ p.transcript.length := by
    simpa only [clock,List.map_append,List.sum_append,offset,SourceCompletion.boundary,
      SourceCompletion.sourceRounds,Nat.add_assoc] using done
  refine child_candidates_freshJobs D R n _ _ _ _ _
    (fun transcript memory => MaskCandidates.saved (sites := sites)
      K f n normal i slack fingerprint transcript (raw memory))
    _ _ scheduled complete _ clocked ?_ _ _ seen
  intro tail
  exact MaskCandidates.saved_append (sites := sites) K f n normal i slack fingerprint
    (raw p.memory) p.transcript tail (Nat.le_trans (Nat.le_add_right ..) done)

theorem native_source_candidate_card (slack : ℕ)
    (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (raw : RawSource.Raw T padded estimates seeds indices fingerprints)
    (t : Transcript) (id : ℕ) (N N' : NodeSpec) (path : List ℕ) :
    (candidates ((ProtocolGrid.schedule K f).primitives n)
        (nodeWire (layout K f n normal i) (t.drop (offset K f n i)))
        (TreeCandidates.allowed K f n normal i)
        (MaskCandidates.saved (sites := sites) K f n normal i slack fingerprint t raw)
        (.source id N N') path).card ≤ 1 := by
  unfold candidates
  exact (Finset.card_filter_le ..).trans
    (MaskCandidates.saved_card (sites := sites) K f n normal i slack fingerprint raw t id)

variable (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
  (raw : D.Memory → RawSource.Raw T padded estimates seeds indices fingerprints)

/-- The child lists used by the next parent, read from a concrete row of
the selected copy and the raw log fixed at its source boundary. -/
def childListsAt {m : ℕ} (children : Fin m → Shape) (path : List ℕ) (a : Fin m)
    (p : Row D) : Finset Message :=
  candidates ((ProtocolGrid.schedule K f).primitives n)
    (nodeWire (layout K f n normal i) (p.transcript.drop (offset K f n i)))
    (TreeCandidates.allowed K f n normal i)
    (MaskCandidates.saved (sites := sites) K f n normal i slack fingerprint p.transcript (raw p.memory))
    (children a) (path ++ [a.val])

theorem childListsAt_source_mean {m id : ℕ} (N N' : NodeSpec) (children : Fin m → Shape)
    (path : List ℕ) (a : Fin m) (source : children a = .source id N N') (j : ℕ) (p : Option (Row D)) :
    expect (freshJobs D R n (firstParents (children a)) j p)
      (fun o => o.elim 0 fun x => ((childListsAt (sites := sites) K f n normal i D slack fingerprint raw children path a x).card : ℝ≥0∞)) ≤ 1 := by
  have empty : firstParents (children a) = [] := by rw [source]; rfl
  rw [empty, freshJobs, expect_pure]
  cases p with
  | none => exact zero_le
  | some p =>
    unfold childListsAt
    rw [source]
    simp only [Option.elim_some]
    exact_mod_cast native_source_candidate_card (sites := sites) K f n normal i slack fingerprint (raw p.memory)
      p.transcript id N N' (path ++ [a.val])

/-- At the actual outer parent boundary, the tuple score read from the
terminal row has the sequential child bound on the original fresh PMF. -/
theorem native_threshold_le {m id : ℕ} (N N' : NodeSpec) (children : Fin m → Shape)
    (shape_eq : layout K f n normal i = .parent id N N' m children)
    (v : ℕ) (hv : v ≤ m) (cap : Fin m → ℝ≥0∞) (p : Option (Row D))
    (atSource : ∀ x, p = some x → x.transcript.length = SourceCompletion.boundary K f n normal i)
    (localMean : ∀ a x, some x ∈ (freshJobs D R n
        (beforeChild (fun a => firstParents (children a)) a) (SourceCompletion.boundary K f n normal i) p).support →
      expect (freshJobs D R n (firstParents (children a))
          (SourceCompletion.boundary K f n normal i + clock (beforeChild (fun a => firstParents (children a)) a))
          (some x))
        (fun o => o.elim 0 fun y =>
          ((childListsAt (sites := sites) K f n normal i D slack fingerprint raw children [] a y).card : ℝ≥0∞)) ≤ cap a) :
    expect (freshJobs D R n (List.ofFn fun a => firstParents (children a)).flatten
        (SourceCompletion.boundary K f n normal i) p)
      (fun o => o.elim 0 fun y => ((thresholdTuples (fun a => (firstSpec (children a)).outputWidth) v
        (fun a => childListsAt (sites := sites) K f n normal i D slack fingerprint raw children [] a y)).card : ℝ≥0∞)) ≤
      ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard v,
        ∏ a, if a ∈ U then (2 : ℝ≥0∞)^((firstSpec (children a)).outputWidth) else cap a := by
  let jobs : Fin m → Jobs := fun a => firstParents (children a)
  let j := SourceCompletion.boundary K f n normal i
  let observe := childListsAt (sites := sites) K f n normal i D slack fingerprint raw children []
  have retained (a : Fin m) (mid last : Row D)
      (reached : some mid ∈ (freshJobs D R n (throughChild jobs a) j p).support)
      (finish : some last ∈ (freshJobs D R n (afterChild jobs a) (j+clock (throughChild jobs a)) (some mid)).support) :
      observe a mid = observe a last := by
    have partition : firstParents (layout K f n normal i) =
        throughChild jobs a ++ (afterChild jobs a ++ [(id,N)]) := by
      rw [shape_eq, firstParents, ← List.append_assoc, child_cut]
    have complete (childId : ℕ) (member : childId ∈ (children a).ids) :
        childId ∈ (firstSources (layout K f n normal i) ++ throughChild jobs a).map Prod.fst := by
      rw [shape_eq, throughChild_eq, ← List.append_assoc]
      exact child_id_in_completed N N' children a (beforeChild jobs a) member
    obtain ⟨start,tail,initial,history,_,length⟩ := freshJobs_extension D R n _ _ reached
    have done : j + clock (throughChild jobs a) ≤ mid.transcript.length := by
      rw [history, List.length_append, atSource start initial, length]
    exact (native_child_candidates_freshJobs (sites := sites) K f n normal i D R slack fingerprint raw
      (children a) ([] ++ [a.val]) _ _ partition complete done _ _ finish).symm
  have conditional := conditional_of_prefix D R n jobs observe cap j p localMean
  rw [← expect_record_eq D R n jobs observe j p
    (fun lists => ((thresholdTuples (fun a => (firstSpec (children a)).outputWidth) v lists).card : ℝ≥0∞)) retained]
  exact record_threshold_le _ D R n jobs observe cap v hv j p conditional

/-- The row at the native parent start has the same law under the parent
tape sampler and the chronological child-block execution above. -/
theorem native_before_parent {m id : ℕ} (N N' : NodeSpec) (children : Fin m → Shape)
    (shape_eq : layout K f n normal i = .parent id N N' m children)
    (leaf : FreshParent.LeafPast K f n normal i) (p : Option (Row D))
    (atSource : ∀ x, p = some x → x.transcript.length = SourceCompletion.boundary K f n normal i) :
    let jobs := (List.ofFn fun a => firstParents (children a)).flatten
    ((PMF.uniformOfFintype (FreshParent.Parents K f n normal i)).bind fun parent =>
      OrderedSuffix.interval (ProtocolGrid.schedule K f) n D R (FreshParent.tape K f n normal i leaf parent)
        (SourceCompletion.boundary K f n normal i) p (clock jobs)) =
      freshJobs D R n jobs (SourceCompletion.boundary K f n normal i) p := by
  dsimp only
  apply native_job_prefix K f D R n normal i _ [(id,N)]
  · change firstParents (layout K f n normal i) = _
    rw [shape_eq, firstParents]
  · exact atSource

end Native

end
end OwfCommit.SubtreeTupleLaw
