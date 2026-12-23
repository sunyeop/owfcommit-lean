import V19ConditionalParent
import V19SubtreeTupleLaw
import InternalCandidateCount

/-! The first regular parent level has seven saved source children.
The actual v19 hash and output widths give a conditional mean at most 32. -/
namespace OwfCommit.V19BottomParent

open NativeHonestTree NativeTape.Reader NativeSenderOpening V19PrivateStopping
open V19CausalIH V19GuardedJobIH V19ReachedParentCount V19TreeCandidates V19ParentLabels
open scoped Classical ENNReal

noncomputable section

private theorem tuples_le (w v : ℕ) (fit : v ≤ 7) (lists : Fin 7 → Finset Message)
    (small : ∀ j, (lists j).card ≤ 1) :
    (thresholdTuples (fun _ => w) v lists).card ≤ Nat.choose 7 v * 2^(v*w) := by
  refine (V19SubtreeTupleLaw.thresholdTuples_card_le (fun _ => w) lists v fit).trans ?_
  calc
    _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin 7)).powersetCard v, ∏ j : Fin 7, if j ∈ U then 2^w else 1 := by
      refine Finset.sum_le_sum fun U _ => Finset.prod_le_prod fun j _ => ?_
      by_cases inside : j ∈ U
      · simp [inside]
      · simp [inside,small]
    _ = _ := by
      have term (U : Finset (Fin 7)) (picked : U ∈ (Finset.univ : Finset (Fin 7)).powersetCard v) :
          (∏ j : Fin 7, if j ∈ U then (2 : ℕ)^w else 1) = 2^(v*w) := by
        have size : U.card = v := (Finset.mem_powersetCard.mp picked).2
        rw [Finset.prod_ite,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,size, ← pow_mul]
        simp [Nat.mul_comm w v]
      rw [Finset.sum_congr rfl term]
      simp

private def height : Shape → ℕ
  | .source .. => 0
  | .parent _ _ _ arity ch => if pos : 0 < arity then height (ch ⟨0,pos⟩) + 1 else 1

private def balanced : Shape → Prop
  | .source .. => True
  | .parent id N N' arity ch =>
    ∀ j, balanced (ch j) ∧ height (ch j)+1 = height (.parent id N N' arity ch)

private theorem height_regular (W : ℕ → NodeSpec × NodeSpec) (l id : ℕ) :
    height (Shape.regular W l id) = l := by
  induction l generalizing id with
  | zero => rfl
  | succ l ih => simp [Shape.regular,height,ih]

private theorem balanced_regular (W : ℕ → NodeSpec × NodeSpec) (l id : ℕ) :
    balanced (Shape.regular W l id) := by
  induction l generalizing id with
  | zero => trivial
  | succ l ih =>
    change ∀ j : Fin 7, balanced (Shape.regular W l (id+1+j.val*subtreeSize l)) ∧
      height (Shape.regular W l (id+1+j.val*subtreeSize l))+1 = height (Shape.regular W (l+1) id)
    intro j
    exact ⟨ih _,by rw [height_regular,height_regular]⟩

private theorem height_native (W : ℕ → NodeSpec × NodeSpec) (arity l : ℕ)
    (N : NodeSpec × NodeSpec) (pos : 0 < arity) : height (Shape.v19 arity l N W) = l+1 := by
  simp [height,Shape.v19,pos,height_regular]

private theorem balanced_native (W : ℕ → NodeSpec × NodeSpec) (arity l : ℕ)
    (N : NodeSpec × NodeSpec) (pos : 0 < arity) : balanced (Shape.v19 arity l N W) := by
  change ∀ j : Fin arity, balanced (Shape.regular W l (1+j.val*subtreeSize l)) ∧
    height (Shape.regular W l (1+j.val*subtreeSize l))+1 = height (Shape.v19 arity l N W)
  intro j
  exact ⟨balanced_regular W _ _,by rw [height_regular,height_native W arity l N pos]⟩

private theorem height_atPath {node outer : Shape} {path : List ℕ} (atNode : AtPath node outer path)
    (levels : balanced outer) : height outer = height node + path.length := by
  induction atNode with
  | here => simp
  | child id N N' ch j atNode ih =>
    obtain ⟨childLevels,step⟩ := levels j
    rw [← step,ih childLevels,List.length_cons]
    omega

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (normal : (V19Grid.schedule K f).normal n = true)
  (i : Fin ((V19Grid.schedule K f).copies.count n))

private abbrev fit := (V19Grid.normal_iff K f n).mp normal
private abbrev grid := V19Grid.thresholdAt K f n (fit K f n normal) ((V19Grid.schedule K f).copies.pair n i).1
private abbrev W := V19Parameters.widths (d n) (grid K f n normal i) (fit K f n normal)
private abbrev first := (W K f n normal i 1).1
private abbrev second := (W K f n normal i 1).2

private theorem bottom_depth (id : ℕ) (path : List ℕ)
    (site : AtPath (Shape.regular (W K f n normal i) 1 id) (V19SourceClock.shape K f n normal i) path) :
    path.length = V19Parameters.depth n := by
  have good : balanced (V19SourceClock.shape K f n normal i) :=
    balanced_native _ _ _ _ (Nat.zero_lt_succ _)
  have outer : height (V19SourceClock.shape K f n normal i) = V19Parameters.depth n + 1 :=
    height_native _ _ _ _ (Nat.zero_lt_succ _)
  have length := height_atPath site good
  rw [outer,height_regular] at length
  omega

/-- The source IDs and widths of the seven children of the actual
lowest regular v19 parent. -/
def leaves (id : ℕ) : Fin 7 → Shape := fun j => Shape.regular (W K f n normal i) 0
  (id+1+j.val*subtreeSize 0)

private theorem allowance (path : List ℕ) (depth : path.length = V19Parameters.depth n) :
    allowed K f n normal i path =
      ((grid K f n normal i).2.1 ⟨0,V19SourceClock.normal_depth_pos K f n normal⟩).val := by
  have pos := V19SourceClock.normal_depth_pos K f n normal
  have nonempty : path.isEmpty = false := by
    cases path <;> simp_all
  simp [allowed,nonempty,depth,pos]

private theorem parent_width : (first K f n normal i).outputWidth = V19Parameters.output n 0 - 37 := by
  have pos := V19SourceClock.normal_depth_pos K f n normal
  change V19Parameters.output n 1 = V19Parameters.output n 0 - 37
  unfold V19Parameters.output
  omega

private theorem parent_hash : (first K f n normal i).hashWidth =
    (((grid K f n normal i).2.1 ⟨0,V19SourceClock.normal_depth_pos K f n normal⟩).val+1) *
      (V19Parameters.output n 0 - 1) - 3 := by
  change V19Parameters.branchWidth
    (if h : 0 < V19Parameters.depth n then (grid K f n normal i).2.1 ⟨0,h⟩ else 0)
    (V19Parameters.output n 0) false = _
  rw [dite_eq_left (V19SourceClock.normal_depth_pos K f n normal)]
  rfl

/-- At a reached first-level regular node, the seven saved source lists
may each contain at most one word. Aborts contribute zero to the mean. -/
theorem mean_le (prior later : Jobs) (id : ℕ) (path : List ℕ)
    (partition : V19ParentJobCoins.jobs K f n normal i = prior ++ (id,first K f n normal i) :: later)
    (site : AtPath (Shape.regular (W K f n normal i) 1 id) (V19SourceClock.shape K f n normal i) path)
    (saved : Transcript → D.Memory → ℕ → Finset Message)
    (q : Row D) (atClock : q.transcript.length = jobClock K f n normal i prior)
    (small : ∀ j : Fin 7, (saved q.transcript q.memory (id+1+j.val*subtreeSize 0)).card ≤ 1) :
    expect (jobFromRow K f D n normal i prior (first K f n normal i) q)
      (fun x => ((reachedWords K f D n normal i id (first K f n normal i) (second K f n normal i)
        (leaves K f n normal i id) path saved x).card : ℝ≥0∞)) ≤ 32 := by
  let v := ((grid K f n normal i).2.1 ⟨0,V19SourceClock.normal_depth_pos K f n normal⟩).val
  let w := V19Parameters.output n 0
  let lists : Fin 7 → Finset Message := fun j =>
    (saved q.transcript q.memory (id+1+j.val*subtreeSize 0)).filter (fun z => z.length = w)
  have free : v ≤ 6 := by dsimp [v]; omega
  have child_cap (j : Fin 7) : (lists j).card ≤ 1 :=
    (Finset.card_filter_le _ _).trans (small j)
  have tuples : earlierTuples K f D n normal i (leaves K f n normal i id) path saved (q.transcript,q.memory) =
      thresholdTuples (fun _ : Fin 7 => w) v lists := by
    change thresholdTuples (fun _ : Fin 7 => w) (allowed K f n normal i path) lists = _
    rw [allowance K f n normal i path (bottom_depth K f n normal i id path site)]
  have count_nat := tuples_le w v (free.trans (by decide : 6 ≤ 7)) lists
  have count : ((thresholdTuples (fun _ : Fin 7 => w) v lists).card : ℝ) ≤ (Nat.choose 7 v : ℝ) * 2^(v*w) := by
    exact_mod_cast count_nat child_cap
  have loose : (2 : ℝ)^(v*w) ≤ 32^(7-v) * 2^(v*w) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 32)) (by positivity : 0 ≤ (2 : ℝ)^(v*w))
  have size : 37 ≤ w := by
    have := V19Parameters.k_min n
    unfold w V19Parameters.output
    omega
  refine (V19ConditionalParent.mean_le K f D n normal i prior later id _ _ (leaves K f n normal i id)
    path saved partition site q atClock).trans ?_
  rw [tuples,parent_width K f n normal i,parent_hash K f n normal i]
  change ENNReal.ofReal (24 + (2 : ℝ)^(w-37+1) *
    ((thresholdTuples (fun _ : Fin 7 => w) v lists).card / 2^((v+1)*(w-1)-3))) ≤ 32
  calc
    _ ≤ ENNReal.ofReal (24 + ((2 : ℝ)^(w-37+1) / 2^((v+1)*(w-1)-3)) *
        ((Nat.choose 7 v : ℝ) * (32^(7-v) * 2^(v*w)))) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc, mul_div_right_comm]
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (count.trans (mul_le_mul_of_nonneg_left loose (by positivity))) (by positivity)
    _ ≤ ENNReal.ofReal 32 := ENNReal.ofReal_le_ofReal (by linarith [InternalCandidateCount.capacity size free])
    _ = 32 := by norm_num

/-- Instantiate the first induction level with the observed raw log. -/
theorem logged_mean_le {T sites padded estimates seeds indices fingerprints : ℕ} (prior later : Jobs) (id : ℕ) (path : List ℕ)
    (partition : V19ParentJobCoins.jobs K f n normal i = prior ++ (id,first K f n normal i) :: later)
    (site : AtPath (Shape.regular (W K f n normal i) 1 id) (V19SourceClock.shape K f n normal i) path)
    (slack : ℕ) (fp : Fin seeds → Bits (d n) → Fin fingerprints)
    (log : D.Memory → V19RawSource.Raw T padded estimates seeds indices fingerprints)
    (q : Row D) (atClock : q.transcript.length = jobClock K f n normal i prior) :
    let saved := fun t mem => V19MaskCandidates.saved (sites := sites) K f n normal i slack fp t (log mem)
    expect (jobFromRow K f D n normal i prior (first K f n normal i) q)
      (fun x => ((reachedWords K f D n normal i id (first K f n normal i) (second K f n normal i)
        (leaves K f n normal i id) path saved x).card : ℝ≥0∞)) ≤ 32 := by
  dsimp only
  apply mean_le K f D n normal i prior later id path partition site _ q atClock
  intro j
  exact V19MaskCandidates.saved_card (sites := sites) K f n normal i slack fp _ _ _

end
end OwfCommit.V19BottomParent
