import OwfCommit.Recording.Roots.RegularCandidateMean
import OwfCommit.Commitment.MaskCount

/-!
# Conditional candidate count at the root

Start at the end of the source commitments in the selected copy. Bound the expected list
size before applying the mask and transfer the bound to the masked candidates.
-/
namespace OwfCommit.RootCandidateMean

open NativeTape.Reader NativeHonestTree NativeTreeProtocol NativeSenderOpening PrivateStopping
open TreeCandidates CausalIH GuardedJobIH ParentCountingLaw SubtreeTupleLaw
open ReachedParentCount ParentComposition RegularCandidateMean
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.SubtreeTupleLaw.uniform_caps from OwfCommit.Trees.SubtreeTupleLaw

private theorem ceiling {arity width free : ℕ} (hn : 0 < arity) (hk : 1680 ≤ width) :
    24 + ((2 : ℝ≥0∞)^(arity+1) / 2^(ThresholdParameters.rootHash arity width free false)) *
      ((Nat.choose arity free : ℝ≥0∞) * (32^(arity-free) * 2^(free*width))) < 25 := by
  have bits : ThresholdParameters.rootHash arity width free false = free*width + arity*width/42 := by
    simp only [ThresholdParameters.rootHash,Bool.false_eq_true,↓reduceIte,Nat.add_mul,Nat.mul_assoc]
    omega
  rw [bits]
  exact ParentBudget.root_ceiling_lt hn hk

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n)) {C : Circuit} (D : Recording C)
private abbrev A := ProtocolGrid.schedule K f
private abbrev layout := SourceCompletion.shape K f n normal i
private abbrev src := SourceCompletion.boundary K f n normal i
private abbrev fit := (ProtocolGrid.normal_iff K f n).mp normal
private abbrev grid := ProtocolGrid.thresholdAt K f n (fit K f n normal) ((A K f).copies.pair n i).1
private abbrev arity := ProtocolGrid.rootPred F n + 1
private abbrev node (second : Bool) := ThresholdParameters.rootSpec n (arity (F := F) n)
  (grid K f n normal i).2.2 (Nat.zero_lt_succ _) second
private abbrev child (a : Fin (arity (F := F) n)) := regular K f n normal i (ThresholdParameters.depth n)
  (1+a.val*subtreeSize (ThresholdParameters.depth n))
private abbrev R := ExchangeGrammar.rule K f

/-- The expectation averages only the remaining parent jobs, for any
conditional sender state at source completion. -/
theorem mean_lt (saved : Transcript → D.Memory → ℕ → Finset Message)
    (stable : ∀ t m tail, src K f n normal i ≤ t.length → saved (t ++ tail) m = saved t m)
    (small : ∀ t m id, (saved t m id).card ≤ 2) (p : Option (Row D))
    (atClock : ∀ x, p = some x → x.transcript.length = src K f n normal i) :
    expect (freshJobs D (R K f) n (firstParents (layout K f n normal i)) (src K f n normal i) p)
      (fun o => o.elim 0 (fun y => ((ParentStep.wordsAt K f D n normal i saved
        (layout K f n normal i) [] y).card : ℝ≥0∞))) < 25 := by
  let N := node K f n normal i false
  let N' := node K f n normal i true
  let ch := child K f n normal i
  let shape := layout K f n normal i
  let β := (grid K f n normal i).2.2.val
  have site : AtPath (.parent 0 N N' (arity (F := F) n) ch) shape [] := AtPath.here
  have part : firstParents shape = [] ++ firstParents (.parent 0 N N' _ ch) ++ [] := by simp [shape,N,N',ch]; rfl
  have start : ∀ x, p = some x → x.transcript.length = jobClock K f n normal i [] := by
    simpa [jobClock,clock] using atClock
  have cond : ChildMeans K f n normal i D saved ch [] [] (fun _ => 32) p := by
    intro a row seen
    let blocks := fun b => firstParents (ch b)
    let before := beforeChild blocks a
    let after := afterChild blocks a ++ [(0,N)]
    obtain ⟨old,tail,was,hist,_,size⟩ := freshJobs_extension D (R K f) n _ _ seen
    have time : row.transcript.length = jobClock K f n normal i before := by
      rw [hist,List.length_append,start old was,size]
      change src K f n normal i + 0 + clock before = src K f n normal i + clock before
      rw [Nat.add_zero]
    have split : firstParents shape = before ++ firstParents (ch a) ++ after := by
      simpa [blocks,before,after] using NestedTupleLaw.child_partition part a
    have actual := RegularCandidateMean.mean_le K f n normal i D saved stable small
      (ThresholdParameters.depth n) (1+a.val*subtreeSize (ThresholdParameters.depth n)) [a.val] before after
      split (site.childAt a) (some row) (fun x was =>
        (congrArg (fun r : Row D => r.transcript.length) (Option.some.inj was)).symm.trans time)
    change expect (freshJobs D (R K f) n (firstParents (ch a)) (src K f n normal i + 0 + clock before) (some row))
      (fun o => o.elim 0 fun y => ((ParentStep.wordsAt K f D n normal i saved (ch a) [a.val] y).card : ℝ≥0∞)) ≤ 32
    rw [Nat.add_zero]
    exact actual
  have allowance : allowed K f n normal i [] = β := rfl
  have ok : allowed K f n normal i [] ≤ arity (F := F) n := Nat.le_of_lt_succ (grid K f n normal i).2.2.isLt
  have bound := subtree_mean_le K f n normal i D saved 0 N N' ch [] [] [] part site stable ok (fun _ => 32) p start cond
  have leafWidth (a : Fin (arity (F := F) n)) : (firstSpec (ch a)).outputWidth = ThresholdParameters.k n := by
    have width : ∀ l id, (firstSpec (regular K f n normal i l id)).outputWidth = ThresholdParameters.output n l := by
      intro l id
      cases l <;> rfl
    exact (width _ _).trans (by simp [ThresholdParameters.output])
  apply lt_of_le_of_lt bound
  simpa only [tupleBudget,leafWidth,allowance,OwfCommit.SubtreeTupleLaw.uniform_caps,N,node,
    ThresholdParameters.rootSpec] using ceiling (free := β) (Nat.zero_lt_succ (ProtocolGrid.rootPred F n))
      (ThresholdParameters.k_min n)

private abbrev localWire (t : Transcript) := t.drop (i.val * (A K f).copies.span n)

/-- A well-formed mask acts by XOR on exactly the unmasked candidate words. -/
theorem mask_image (positive : 1 ≤ n) (wire : Transcript) (lists : ℕ → Finset Message)
    (packet : Message) (mask : Bits ((A K f).inputPred n+1))
    (ok : InteractiveHashing.decodeBits ((A K f).inputPred n+1) packet = some mask) :
    masked K f n normal i positive wire packet lists =
      (unmasked K f n normal i positive wire lists).image (fun w =>
        HonestOpening.maskString w (NativeTrialCoupling.castWord (ProtocolGrid.inputWidth K f n positive) mask)) := by
  simp only [masked,ok,unmasked,Finset.image_image]
  rfl

theorem mask_card (positive : 1 ≤ n) (wire : Transcript) (lists : ℕ → Finset Message)
    (packet : Message) (mask : Bits ((A K f).inputPred n+1))
    (ok : InteractiveHashing.decodeBits ((A K f).inputPred n+1) packet = some mask) :
    (masked K f n normal i positive wire packet lists).card =
      (unmasked K f n normal i positive wire lists).card := by
  rw [mask_image K f n normal i positive wire lists packet mask ok]
  apply Finset.card_image_of_injective
  intro x y eq
  funext j
  have bit := congrFun eq j
  change xor (x j) _ = xor (y j) _ at bit
  cases h : NativeTrialCoupling.castWord (ProtocolGrid.inputWidth K f n positive) mask j <;> simpa [h] using bit

theorem unmasked_le (positive : 1 ≤ n) (wire : Transcript) (lists : ℕ → Finset Message) :
    (unmasked K f n normal i positive wire lists).card ≤ MaskCount.rootCount K f n normal i wire lists := by
  let zero : Bits ((A K f).inputPred n+1) := fun _ => false
  have ok := InteractiveHashing.decodeBits_ofFn zero
  rw [← mask_card K f n normal i positive wire lists _ zero ok]
  exact MaskCount.card_le_rootCount K f n normal i positive wire _ lists

/-- At a fixed source history the remaining parent coins and the sender's
own measurements give the manuscript's strict bound on the unmasked list. -/
theorem fixed_unmasked_lt (positive : 1 ≤ n) (lists : ℕ → Finset Message)
    (small : ∀ id, (lists id).card ≤ 2) (p : Option (Row D))
    (atClock : ∀ x, p = some x → x.transcript.length = src K f n normal i) :
    expect (freshJobs D (R K f) n (firstParents (layout K f n normal i)) (src K f n normal i) p)
      (fun o => o.elim 0 fun y => ((unmasked K f n normal i positive (localWire K f n i y.transcript) lists).card : ℝ≥0∞))
      < 25 := by
  apply lt_of_le_of_lt _ (mean_lt K f n normal i D (fun _ _ => lists) (fun _ _ _ _ => rfl)
    (fun _ _ id => small id) p atClock)
  apply expect_mono
  rintro (_ | y)
  · exact le_rfl
  · change ((unmasked K f n normal i positive (localWire K f n i y.transcript) lists).card : ℝ≥0∞) ≤
      (MaskCount.rootCount K f n normal i (localWire K f n i y.transcript) lists : ℝ≥0∞)
    exact_mod_cast unmasked_le K f n normal i positive (localWire K f n i y.transcript) lists

private def emit : Option (Row D) → PMF (Option (PostMaskCut.Masked C D.Memory))
  | none => PMF.pure none
  | some y => PostMaskCut.sendMask (PreKeyExecution.boundary (A K f) n i)
      y.transcript (y.control,y.state) y.memory

/-- Every mask is emitted by the original sender from the post-parent
posterior. Source abort, parent abort and mask abort carry score zero. -/
theorem fixed_masked_le (positive : 1 ≤ n) (lists : ℕ → Finset Message)
    (small : ∀ id, (lists id).card ≤ 2) (p : Option (Row D))
    (atClock : ∀ x, p = some x → x.transcript.length = src K f n normal i) :
    expect ((freshJobs D (R K f) n (firstParents (layout K f n normal i)) (src K f n normal i) p).bind
      (emit K f n i D))
      (fun o => o.elim 0 fun m => ((masked K f n normal i positive (localWire K f n i m.transcript)
        m.packet lists).card : ℝ≥0∞)) ≤ 32 := by
  rw [expect_bind]
  apply le_trans _ (le_trans (mean_lt K f n normal i D (fun _ _ => lists)
    (fun _ _ _ _ => rfl) (fun _ _ id => small id) p atClock).le (by norm_num : (25:ℝ≥0∞) ≤ 32))
  apply expect_mono
  rintro (_ | y)
  · simp [emit]
  · exact MaskCount.sendMask_le K f n normal i positive (fun _ (_ : D.Memory) => lists)
      _ y.transcript (y.control,y.state) y.memory

end
end OwfCommit.RootCandidateMean
