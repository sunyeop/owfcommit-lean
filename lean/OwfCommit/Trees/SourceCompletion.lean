import OwfCommit.Trees.ExchangeGrammar
import OwfCommit.Protocol.BranchExecution

/-! Source completion is an actual clock in the native sources-first
scheduler, before the internal and root work and the public key reply. -/
namespace OwfCommit.SourceCompletion

open NativeHonestTree NativeTreeProtocol NativeTape.Reader TwoPhaseCommitment
open BranchExecution (answerAt)
open scoped Classical
noncomputable section

private theorem clock_append (l r : Jobs) : clock (l++r) = clock l + clock r := by
  simp [clock]

private theorem clock_flat {arity : ℕ} (jobs : Fin arity → Jobs) :
    clock ((List.ofFn jobs).flatten) = ∑ i, clock (jobs i) := by
  simp [clock, List.map_flatten, List.map_ofFn, List.sum_flatten, List.sum_ofFn]

/-- The executable first pass has precisely the public source list and then
precisely the public parent list. This holds for every sender tape. -/
theorem native_jobs {l : ℕ} (code : Bits l → Message) (shape : Shape) (width : ℕ)
    (H : HonestOpening.Primitives) (a : Bits (sender code shape (width+1)).width) :
    let P := program code shape width
    let T := (P.tape a).firstTree H.image
    P.firstJobs H a = T.sources ++ T.parents ∧
      publicJobs T.sources = firstSources shape ∧ publicJobs T.parents = firstParents shape ∧
      rounds T.sources = clock (firstSources shape) := by
  dsimp only
  let P := program code shape width
  have shapeEq : shapeOf (P.tape a) = shape := tree_shape code shape _
  obtain ⟨source,parent⟩ := firstMetadata H.image (P.tape a)
  rw [shapeEq] at source parent
  exact ⟨rfl,source,parent,(clock_jobs _).trans (congrArg clock source)⟩

/-- Concatenation in the first scheduler means that every source exchange
precedes the first parent exchange, even if one block is empty. -/
theorem firstClock_split (shape : Shape) :
    ProtocolGrid.firstClock shape = clock (firstSources shape) + clock (firstParents shape) :=
  clock_append _ _

theorem source_eq_firstClock_iff (shape : Shape) :
    clock (firstSources shape) = ProtocolGrid.firstClock shape ↔ clock (firstParents shape) = 0 := by
  rw [firstClock_split]
  omega

/-- A regular depth-zero subtree has no pending parent exchanges. -/
theorem regular_zero_coincident (widths : ℕ → NodeSpec × NodeSpec) (start : ℕ) :
    clock (firstSources (Shape.regular widths 0 start)) = ProtocolGrid.firstClock (Shape.regular widths 0 start) := by
  exact (source_eq_firstClock_iff _).2 rfl

/-- The explicit root remains present when the regular subtree has depth zero. In this case
only the root runs after the sources. -/
theorem thresholdTree_parents_zeroDepth (arity : ℕ) (root : NodeSpec × NodeSpec)
    (widths : ℕ → NodeSpec × NodeSpec) : firstParents (Shape.thresholdTree arity 0 root widths) = [(0,root.1)] := by
  simp [Shape.thresholdTree, Shape.regular, firstParents]

private theorem rounds_pos (spec : NodeSpec) : 0 < spec.rounds := by
  have fit := spec.outputFit
  unfold NodeSpec.rounds NodeSpec.challenges
  omega

private theorem thresholdTree_parentClock_pos (arity depth : ℕ) (root : NodeSpec × NodeSpec)
    (widths : ℕ → NodeSpec × NodeSpec) : 0 < clock (firstParents (Shape.thresholdTree arity depth root widths)) := by
  change 0 < clock (_ ++ [(0,root.1)])
  rw [clock_append]
  have pos : 0 < clock [(0,root.1)] := by simpa [clock] using rounds_pos root.1
  omega

private theorem regular_sources (widths : ℕ → NodeSpec × NodeSpec) (depth start : ℕ) :
    clock (firstSources (Shape.regular widths depth start)) = 7^depth * (widths 0).1.rounds := by
  induction depth generalizing start with
  | zero => simp [Shape.regular,firstSources,clock]
  | succ depth ih =>
    simp only [Shape.regular,firstSources,clock_flat,ih,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
    ac_rfl

/-- The first-source block has one native source clock for each leaf. -/
theorem thresholdTree_sourceRounds (arity depth : ℕ) (root : NodeSpec × NodeSpec)
    (widths : ℕ → NodeSpec × NodeSpec) :
    clock (firstSources (Shape.thresholdTree arity depth root widths)) = arity * 7^depth * (widths 0).1.rounds := by
  simp only [Shape.thresholdTree,firstSources,clock_flat,regular_sources,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Nat.mul_assoc]
  rfl

section Grid

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)

abbrev A := ProtocolGrid.schedule K f
private abbrev fit := (ProtocolGrid.normal_iff K f n).mp normal

variable (i : Fin ((A K f).copies.count n))

/-- The actual component shape uses the public threshold of the copy. -/
def shape : Shape := ExchangeGrammar.shapeAt K f n (fit K f n normal) ((A K f).copies.pair n i).1

def sourceRounds : ℕ := clock (firstSources (shape K f n normal i))

def parentRounds : ℕ := clock (firstParents (shape K f n normal i))

/-- Number of public exchanges completed immediately after all source
commitments in this actual scheduled copy. -/
def boundary : ℕ := i.val * (A K f).copies.span n + sourceRounds K f n normal i

/-- This first-block size is independent of the component threshold.
The source label has `7 * max n (d n)` total bits. -/
theorem sourceRounds_eq :
    sourceRounds K f n normal i = ((A K f).inputPred n+1) * 7^(ThresholdParameters.depth n) *
      (2 * (7 * max n (d n) - ThresholdParameters.output n 0)) := by
  unfold sourceRounds shape ExchangeGrammar.shapeAt ThresholdParameters.tree
  rw [thresholdTree_sourceRounds]
  rw [ProtocolGrid.inputPred_eq K f n]
  rfl

include normal in
/-- Every normal security length has positive regular depth. -/
theorem normal_depth_pos : 0 < ThresholdParameters.depth n := by
  apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
  have len := fit K f n normal
  have pos := ThresholdParameters.output_pos n 0
  simp only [pow_zero]
  omega

/-- The public grammar begins with exactly the source exchange rules,
then parent rules before the key and digest slots. -/
theorem grammar_prefix :
    let T := (A K f)
    let Fmt := ExchangeGrammar.copyFormat (shape K f n normal i) (T.setup n)
    ∃ rest : ExchangeGrammar.ExchangeRules,
      Fmt.openerPrefix = ExchangeGrammar.phaseRules (firstSources (shape K f n normal i)) ++ rest ∧
      (ExchangeGrammar.phaseRules (firstSources (shape K f n normal i))).length = sourceRounds K f n normal i := by
  dsimp only
  unfold ExchangeGrammar.CopyFormat.openerPrefix ExchangeGrammar.copyFormat
  simp only [ExchangeGrammar.phaseRules,List.flatMap_append,List.append_assoc]
  refine ⟨_,rfl,?_⟩
  exact ExchangeGrammar.phaseRules_length _

/-- The remainder from the source cut to the selected pre-key cut is exactly
its parent clock, including the native root. -/
theorem preKey_split : PreKeyExecution.boundary (A K f) n i =
    boundary K f n normal i + parentRounds K f n normal i := by
  have grammar := ExchangeGrammar.grammarAt K f n (fit K f n normal) ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2
  have first : (A K f).firstRounds n = ProtocolGrid.firstClock (shape K f n normal i) := grammar.1.1.symm
  rw [PreKeyExecution.boundary,boundary,sourceRounds,parentRounds,first,firstClock_split,Nat.add_assoc]

theorem parentRounds_pos : 0 < parentRounds K f n normal i := by
  unfold parentRounds shape ExchangeGrammar.shapeAt ThresholdParameters.tree
  exact thresholdTree_parentClock_pos _ _ _ _

theorem start_le_boundary : i.val * (A K f).copies.span n ≤ boundary K f n normal i := Nat.le_add_right _ _

theorem boundary_le_preKey : boundary K f n normal i ≤ PreKeyExecution.boundary (A K f) n i := by
  rw [preKey_split K f n normal i]
  exact Nat.le_add_right _ _

theorem boundary_lt_preKey : boundary K f n normal i < PreKeyExecution.boundary (A K f) n i := by
  rw [preKey_split K f n normal i]
  exact Nat.lt_add_of_pos_right (parentRounds_pos K f n normal i)

theorem boundary_lt_digest : boundary K f n normal i < answerAt (A K f) n i :=
  (boundary_le_preKey K f n normal i).trans_lt (Nat.lt_succ_self _)

private theorem digest_lt_end : answerAt (A K f) n i < (i.val+1)*(A K f).copies.span n := by
  rw [answerAt,PreKeyExecution.boundary,Nat.succ_mul]
  have room : (A K f).firstRounds n + 1 < (A K f).copies.span n := by
    change (A K f).firstRounds n + 1 < (A K f).firstRounds n + 3 + (A K f).secondRounds n + 1
    omega
  omega

theorem boundary_lt_end : boundary K f n normal i < (i.val+1)*(A K f).copies.span n :=
  (boundary_lt_digest K f n normal i).trans (digest_lt_end K f n i)

theorem boundary_interval :
    i.val * (A K f).copies.span n ≤ boundary K f n normal i ∧
      boundary K f n normal i ≤ PreKeyExecution.boundary (A K f) n i ∧
      PreKeyExecution.boundary (A K f) n i < (i.val+1)*(A K f).copies.span n :=
  ⟨start_le_boundary K f n normal i,boundary_le_preKey K f n normal i,
    (Nat.lt_succ_self _).trans (digest_lt_end K f n i)⟩

/-- The two capture clocks lie within the actual stopped protocol's horizon. -/
theorem boundary_lt_horizon (R : PublicStop.Rule) :
    boundary K f n normal i < (R.protocol (A K f).copies.protocol).rounds n := by
  have count : (R.protocol (A K f).copies.protocol).rounds n = (A K f).copies.count n*(A K f).copies.span n := by
    change (if (A K f).normal n then (A K f).copies.count n*(A K f).copies.span n else 1) = _
    simp [normal]
  rw [count]
  exact (boundary_lt_end K f n normal i).trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt))

/-- No source, pre-key, or digest clock of a previous copy lies in the
source-or-key interval of a later copy. -/
theorem digest_lt_boundary_of_copy_lt {i j : Fin ((A K f).copies.count n)} (ordered : i.val < j.val) :
    answerAt (A K f) n i < boundary K f n normal j :=
  (digest_lt_end K f n i).trans_le ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ordered)).trans
    (start_le_boundary K f n normal j))

theorem preKey_lt_boundary_of_copy_lt {i j : Fin ((A K f).copies.count n)} (ordered : i.val < j.val) :
    PreKeyExecution.boundary (A K f) n i < boundary K f n normal j :=
  (Nat.lt_succ_self _).trans (digest_lt_boundary_of_copy_lt K f n normal ordered)

theorem boundary_lt_of_copy_lt {i j : Fin ((A K f).copies.count n)} (ordered : i.val < j.val) :
    boundary K f n normal i < boundary K f n normal j :=
  (boundary_lt_digest K f n normal i).trans (digest_lt_boundary_of_copy_lt K f n normal ordered)

theorem boundary_injective : Function.Injective (boundary K f n normal) := by
  intro i j h
  apply Fin.ext
  by_contra different
  rcases lt_or_gt_of_ne different with lt | gt
  · exact (ne_of_lt (boundary_lt_of_copy_lt K f n normal lt)) h
  · exact (ne_of_lt (boundary_lt_of_copy_lt K f n normal gt)) h.symm

theorem source_key_disjoint (j : Fin ((A K f).copies.count n)) :
    boundary K f n normal i ≠ PreKeyExecution.boundary (A K f) n j := by
  rcases lt_trichotomy i.val j.val with lt | same | gt
  · exact ne_of_lt ((boundary_lt_of_copy_lt K f n normal lt).trans_le (boundary_le_preKey K f n normal j))
  · obtain rfl := Fin.ext same
    exact ne_of_lt (boundary_lt_preKey K f n normal i)
  · exact ne_of_gt (preKey_lt_boundary_of_copy_lt K f n normal gt)

end Grid
end
end OwfCommit.SourceCompletion
