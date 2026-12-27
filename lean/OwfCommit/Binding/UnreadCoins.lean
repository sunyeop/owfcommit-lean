import OwfCommit.Binding.ContinuationTrial

/-! Resample the unread receiver tape after the actual post-mask operation. -/
namespace OwfCommit.UnreadCoins

open TwoPhaseCommitment SharedCommitment NativeSenderOpening
open KeyInjection BranchExecution PrivateStopping PublicHashKey RecordedRun
open NativeTape.Reader NativeHonestTree
open scoped Classical

noncomputable section

section Layout

variable (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n))

abbrev Earlier := {j : Fin (A.copies.count n) // j < i}
abbrev Later := {j : Fin (A.copies.count n) // i < j}

/-- The first-phase coordinates of the selected tree, and all earlier copies. -/
abbrev Past (width : ℕ) :=
  Bits width × (Earlier A n i → Bits (A.copies.receiverWidth n))

/-- The selected key and second-phase coordinates, and all later copies.
The selected branch bit is specified separately. -/
abbrev Future (width : ℕ) :=
  (Bits (A.setup n).keyWidth × Bits (A.treeReceiver n - width)) ×
    (Later A n i → Bits (A.copies.receiverWidth n))

def splitTree {width total : ℕ} (fit : width ≤ total) : Bits total ≃ Bits width × Bits (total-width) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le fit)).symm (Equiv.refl Bool)).trans (splitTape _ _)

theorem splitTree_first {width total : ℕ} (fit : width ≤ total) (u : Bits total) (j : Fin width) :
    (splitTree fit u).1 j = u (Fin.castLE fit j) := by
  rfl

theorem splitTree_right_agree {width total : ℕ} (fit : width ≤ total) (u v : Bits total)
    (same : (splitTree fit u).2 = (splitTree fit v).2) (j : Fin total) (late : width ≤ j.val) :
    u j = v j := by
  let k : Fin (total-width) := ⟨j.val-width,by have := j.isLt; omega⟩
  have index : Fin.cast (Nat.add_sub_of_le fit) (Fin.natAdd width k) = j := by
    apply Fin.ext
    change width + (j.val - width) = j.val
    omega
  have h := congrFun same k
  change u (Fin.cast (Nat.add_sub_of_le fit) (Fin.natAdd width k)) =
    v (Fin.cast (Nat.add_sub_of_le fit) (Fin.natAdd width k)) at h
  simpa only [index] using h

private def splitCopies (X : Type) : ({j : Fin (A.copies.count n) // j ≠ i} → X) ≃
    (Earlier A n i → X) × (Later A n i → X) where
  toFun f := (fun j => f ⟨j,ne_of_lt j.2⟩, fun j => f ⟨j,ne_of_gt j.2⟩)
  invFun p j := if earlier : j.1 < i then p.1 ⟨j,earlier⟩
    else p.2 ⟨j,lt_of_le_of_ne (le_of_not_gt earlier) (Ne.symm j.2)⟩
  left_inv f := by
    funext j
    simp only
    split <;> rfl
  right_inv p := by
    apply Prod.ext <;> funext j
    · exact dite_eq_left j.2
    · exact dite_eq_right (not_lt_of_ge j.2.le)

def splitCoins {width : ℕ} (fit : width ≤ A.treeReceiver n) :
    Coins A n i ≃ Past A n i width × Future A n i width where
  toFun z :=
    let tree := splitTree fit z.1.2
    let copies := splitCopies A n i _ z.2
    ((tree.1,copies.1),((z.1.1,tree.2),copies.2))
  invFun p := ((p.2.1.1,(splitTree fit).symm (p.1.1,p.2.1.2)),
    (splitCopies A n i _).symm (p.1.2,p.2.2))
  left_inv z := by simp
  right_inv p := by simp

def join {width : ℕ} (fit : width ≤ A.treeReceiver n) (b : Bool)
    (past : Past A n i width) (future : Future A n i width) : Tape A n :=
  force A n i b ((splitCoins A n i fit).symm (past,future))

def blankFuture (width : ℕ) : Future A n i width := ((fun _ => false,fun _ => false),fun _ _ => false)

theorem join_early {width : ℕ} (fit : width ≤ A.treeReceiver n) (b : Bool)
    (past : Past A n i width) (future : Future A n i width) (j : Earlier A n i) :
    A.copies.receiverTape n (join A n i fit b past future) j = past.2 j := by
  rw [join,(force_read A n i _ _).2.2.2 ⟨j.1,ne_of_lt j.2⟩]
  exact dite_eq_left j.2

theorem join_late {width : ℕ} (fit : width ≤ A.treeReceiver n) (b : Bool)
    (past : Past A n i width) (future : Future A n i width) (j : Later A n i) :
    A.copies.receiverTape n (join A n i fit b past future) j = future.2 j := by
  rw [join,(force_read A n i _ _).2.2.2 ⟨j.1,ne_of_gt j.2⟩]
  exact dite_eq_right (not_lt_of_ge j.2.le)

theorem join_selected {width : ℕ} (fit : width ≤ A.treeReceiver n) (b : Bool)
    (past : Past A n i width) (future : Future A n i width) :
    let own := A.copies.receiverTape n (join A n i fit b past future) i
    (A.setup n).key own = future.1.1 ∧ (A.setup n).branch own = b ∧
      splitTree fit ((A.setup n).receiverTreeTape own) = (past.1,future.1.2) := by
  have own := force_read A n i b ((splitCoins A n i fit).symm (past,future))
  exact ⟨own.1,own.2.1,own.2.2.1.trans (by rfl) ▸ (splitTree fit).apply_symm_apply _⟩

end Layout

section NativeTree

open ThresholdParameters

private def phaseWidth (s : Shape) : ℕ := (table (firstSources s ++ firstParents s)).width

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)

private abbrev A := ProtocolGrid.schedule K f
private abbrev normalLength := (ProtocolGrid.normal_iff K f n).mp normal

def firstWidth (i : Fin ((A K f).copies.count n)) : ℕ :=
  phaseWidth (ExchangeGrammar.shapeAt K f n (normalLength K f n normal) ((A K f).copies.pair n i).1)

theorem firstWidth_le (i : Fin ((A K f).copies.count n)) : firstWidth K f n normal i ≤ (A K f).treeReceiver n := by
  let h := normalLength K f n normal
  let θ := ProtocolGrid.thresholdAt K f n h ((A K f).copies.pair n i).1
  let s := tree (d n) θ h (Nat.zero_lt_succ _)
  have base := (ProtocolGrid.receiverWidth_eq K f n h).symm
  rw [ProtocolGrid.inputPred_eq K f n] at base
  have widths : (receiver s).width = (A K f).treeReceiver n :=
    (ProtocolGrid.clock_width_agreement θ (ProtocolGrid.firstVariant h) h (Nat.zero_lt_succ _)).2.2.trans base
  change phaseWidth s ≤ _
  rw [← widths]
  exact Nat.le_add_right _ _

private def FirstOnly {H input a b s r : _} (width : ℕ) (T : TreeCode H input a b s r) : Prop :=
  ∀ u v : Bits r, (∀ j, j.val < width → u j = v j) → T.firstReply u = T.firstReply v

private theorem firstReply_clocks {H input a b a' b' s r : _} (width : ℕ)
    (ha : a = a') (hb : b = b') (T : TreeCode H input a b s r) (ok : FirstOnly width T) :
    FirstOnly width (ha ▸ hb ▸ T : TreeCode H input a' b' s r) := by
  cases ha
  cases hb
  exact ok

private theorem normalFirst {d : ℕ → ℕ} {n pred : ℕ} (f : FunctionFamily d)
    (h : output n 0 < n) (target : Message → Message → Message) (mask : Message → Message → Bool)
    (θ : Grid n (pred+1)) : FirstOnly (phaseWidth (tree (d n) θ h (Nat.zero_lt_succ _)))
      (ProtocolGrid.normalCode (f n) h target mask θ) := by
  unfold ProtocolGrid.normalCode
  apply firstReply_clocks
  intro u v same
  let s := tree (d n) θ h (Nat.zero_lt_succ _)
  let widths := (ProtocolGrid.clock_width_agreement (d := d n) θ (ProtocolGrid.firstVariant h) h (Nat.zero_lt_succ _)).2.2
  let l := table (firstSources s ++ firstParents s)
  let r := table (secondOrder s)
  let u' := ProtocolGrid.prefixBits widths.le u
  let v' := ProtocolGrid.prefixBits widths.le v
  have left : (splitTape l.width r.width u').1 = (splitTape l.width r.width v').1 := by
    funext j
    exact same _ j.isLt
  change fixedReply (repliesTo (l.read (splitTape l.width r.width u').1) _ ) =
    fixedReply (repliesTo (l.read (splitTape l.width r.width v').1) _ )
  rw [left]

private theorem first_congr (i : Fin ((A K f).copies.count n)) :
    FirstOnly (firstWidth K f n normal i)
      ((A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2) := by
  let h := normalLength K f n normal
  refine ProtocolGrid.threshold_induction K f n h ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2
    (fun θ {_ _ _ _ _ _} code => FirstOnly (phaseWidth (tree (d n) θ h (Nat.zero_lt_succ _))) code) ?_
  exact normalFirst f h _ _

/-- Scheduled first-phase replies use exactly the leading block certified by
the native tree reader. The right block is available for a subsequent draw. -/
theorem selected_first_reply (i : Fin ((A K f).copies.count n))
    (u v : Bits ((A K f).treeReceiver n))
    (same : (splitTree (firstWidth_le K f n normal i) u).1 = (splitTree (firstWidth_le K f n normal i) v).1) :
    ((A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2).firstReply u =
      ((A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2).firstReply v := by
  apply first_congr K f n normal i
  intro j early
  let k : Fin (firstWidth K f n normal i) := ⟨j.val,early⟩
  have index : Fin.castLE (firstWidth_le K f n normal i) k = j := Fin.ext rfl
  simpa only [splitTree_first,index] using congrFun same k

end NativeTree

section Replay

open PrefixExecution

variable (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n)) (R : PublicStop.Rule)
  {width : ℕ} (fit : width ≤ A.treeReceiver n)

private abbrev cut := PreKeyExecution.boundary A n i

theorem reply_before (normal : A.normal n = true)
    (first : ∀ u v, (splitTree fit u).1 = (splitTree fit v).1 →
      (A.tree n (A.copies.pair n i).1 (A.copies.pair n i).2).firstReply u =
        (A.tree n (A.copies.pair n i).1 (A.copies.pair n i).2).firstReply v)
    (b c : Bool) (past : Past A n i width) (future other : Future A n i width)
    (t : Transcript) (early : t.length < cut A n i) (m : Message) :
    wire A n R (join A n i fit b past future) t m = wire A n R (join A n i fit c past other) t m := by
  have room : A.firstRounds n < A.copies.span n := by
    change A.firstRounds n < A.firstRounds n + 3 + A.secondRounds n + 1
    omega
  have spanPos : 0 < A.copies.span n := Nat.zero_lt_succ _
  let slot := t.length / A.copies.span n
  have slotBound : slot < i.val + 1 := by
    apply (Nat.div_lt_iff_lt_mul spanPos).2
    rw [Nat.succ_mul]
    unfold cut PreKeyExecution.boundary at early
    omega
  let j : Fin (A.copies.count n) := ⟨slot,slotBound.trans_le i.isLt⟩
  let pre := t.take (j.val * A.copies.span n)
  let localWire := t.drop (j.val * A.copies.span n)
  have preLen : pre.length = j.val * A.copies.span n := by
    rw [List.length_take,Nat.min_eq_left (Nat.div_mul_le_self _ _)]
  have suffixLen : localWire.length = t.length % A.copies.span n := by
    rw [List.length_drop]
    have rem := Nat.mod_add_div t.length (A.copies.span n)
    rw [Nat.mul_comm] at rem
    change t.length % A.copies.span n + j.val * A.copies.span n = t.length at rem
    omega
  have split : pre ++ localWire = t := List.take_append_drop _ _
  have inside : localWire.length < A.copies.span n := suffixLen ▸ Nat.mod_lt _ spanPos
  rw [← split]
  change (R.protocol A.copies.protocol).reply n (join A n i fit b past future) (pre ++ localWire) m =
    (R.protocol A.copies.protocol).reply n (join A n i fit c past other) (pre ++ localWire) m
  simp only [PublicStop.Rule.protocol,A.copies.reply_at_copy n normal _ j pre localWire preLen inside m]
  by_cases same : j = i
  · have offset : pre.length = i.val * A.copies.span n := by simpa only [same] using preLen
    have before : localWire.length < A.firstRounds n := by
      rw [← split,List.length_append,offset,cut,PreKeyExecution.boundary] at early
      omega
    rw [same]
    congr 1
    change (A.setup n).replyWire _ _ localWire m = (A.setup n).replyWire _ _ localWire m
    simp only [CopySetup.replyWire,before,ite_true]
    refine congrFun (congrFun (first _ _ ?_) localWire) m
    rw [(join_selected A n i fit b past future).2.2,(join_selected A n i fit c past other).2.2]
  · have earlier : j < i := by
      have diff : j.val ≠ i.val := fun eq => same (Fin.ext eq)
      change j.val < i.val
      have bound : j.val < i.val + 1 := slotBound
      omega
    rw [join_early A n i fit b past future ⟨j,earlier⟩,join_early A n i fit c past other ⟨j,earlier⟩]

/-- Draw all the unread blocks after the saved event. Equality of the saved
law at fixed past includes every private field that the experiment retains. -/
theorem replay {X Y : Type} (b : Bool) (before : Tape A n → PMF X) (after : Tape A n → X → PMF Y)
    (same : ∀ past future other, before (join A n i fit b past future) = before (join A n i fit b past other)) :
    ((PMF.uniformOfFintype (Coins A n i)).bind fun z =>
      (before (force A n i b z)).bind (after (force A n i b z))) =
    ((PMF.uniformOfFintype (Past A n i width)).bind fun past =>
      (before (join A n i fit b past (blankFuture A n i width))).bind fun x =>
        (PMF.uniformOfFintype (Future A n i width)).bind fun future => after (join A n i fit b past future) x) := by
  rw [← PermutationDecoder.map_uniform (splitCoins A n i fit).symm,PMF.bind_map,
    uniform_pair,PMF.bind_bind]
  congr 1
  funext past
  rw [PMF.bind_map]
  change ((PMF.uniformOfFintype (Future A n i width)).bind fun future =>
    (before (join A n i fit b past future)).bind (after (join A n i fit b past future))) = _
  simp_rw [same past _ (blankFuture A n i width)]
  exact PMF.bind_comm _ _ _

end Replay

section Runs

open OrderedArrival

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
  (i : Fin ((A K f).copies.count n)) (normal : (A K f).normal n = true)
  (choose : Predicate D (A K f) n) (active : Active (A K f) n)

/-- The unchanged pre-key process includes private recording and the pruning
of all previous hits. Both branches and all unread bits can vary. -/
theorem pending (b c : Bool) (past : Past (A K f) n i (firstWidth K f n normal i))
    (future other : Future (A K f) n i (firstWidth K f n normal i)) :
    (pruned D (A K f) n R choose (join (A K f) n i (firstWidth_le K f n normal i) b past future) active).run
      (cut (A K f) n i) =
    (pruned D (A K f) n R choose (join (A K f) n i (firstWidth_le K f n normal i) c past other) active).run
      (cut (A K f) n i) := by
  apply PendingPrefix.run_congr_before
  exact reply_before (A K f) n i R (firstWidth_le K f n normal i) normal
    (selected_first_reply K f n normal i) b c past future other

def savedMask (tape : Tape (A K f) n) : PMF (Option (Saved D)) :=
  ((pruned D (A K f) n R choose tape active).run (cut (A K f) n i)).bind
    (emission D (cut (A K f) n i))

/-- Resampling leaves the actual emitted mask, private slots and their
normalised quantum posterior jointly unchanged at fixed past coins. -/
theorem savedMask_eq (b c : Bool) (past : Past (A K f) n i (firstWidth K f n normal i))
    (future other : Future (A K f) n i (firstWidth K f n normal i)) :
    savedMask K f D R n i choose active (join (A K f) n i (firstWidth_le K f n normal i) b past future) =
    savedMask K f D R n i choose active (join (A K f) n i (firstWidth_le K f n normal i) c past other) := by
  unfold savedMask
  rw [pending K f D R n i normal choose active b c past future other]

end Runs

section Experiment

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

/-- The key block in the delayed draw can be supplied by the actual
native target-hash key sampler. The two remaining draws are independent. -/
theorem future_key (n : ℕ) (i : Fin ((A I.wire f).copies.count n)) (width : ℕ)
    {Y : Type} (read : Future (A I.wire f) n i width → PMF Y) :
    (PMF.uniformOfFintype (Future (A I.wire f) n i width)).bind read =
      (Index.keys F n).bind fun key =>
        (PMF.uniformOfFintype (Bits ((A I.wire f).treeReceiver n-width))).bind fun second =>
          (PMF.uniformOfFintype (Later (A I.wire f) n i → Bits ((A I.wire f).copies.receiverWidth n))).bind
            fun later => read ((KeyInjection.send I f n key,second),later) := by
  simp only [Future,uniform_pair,PMF.bind_bind,PMF.bind_map,Function.comp_apply]
  rw [← KeyInjection.send_law I f n,PMF.bind_map]
  rfl

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
  (i : Fin ((A I.wire f).copies.count n)) (normal : (A I.wire f).normal n = true)
  (choose : Predicate D (A I.wire f) n) (active : Active (A I.wire f) n)
  {W : ℕ} (slots : D.Memory → Fin ((A I.wire f).copies.count n) → Slots F n W)
  (L : InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

/-- The actual forced fresh-word law delays the selected key, selected
second-phase tape, and all later copies until after the saved mask. -/
theorem experiment : OrderedFresh.experiment I f D R n i choose active slots L negate positive =
    let width := firstWidth I.wire f n normal i
    let fit := firstWidth_le I.wire f n normal i
    let A := A I.wire f
    (PMF.uniformOfFintype (Past A n i width)).bind fun past =>
      (savedMask I.wire f D R n i choose active (join A n i fit true past (blankFuture A n i width))).bind fun row =>
        (PMF.uniformOfFintype (Future A n i width)).bind fun future =>
          OrderedFresh.physicalRead I f D R n i slots L negate positive (join A n i fit true past future) row := by
  unfold OrderedFresh.experiment
  simp only [← PMF.bind_bind]
  exact replay (A I.wire f) n i (firstWidth_le I.wire f n normal i) true
    (savedMask I.wire f D R n i choose active) (OrderedFresh.physicalRead I f D R n i slots L negate positive)
    (savedMask_eq I.wire f D R n i normal choose active true true)

end Experiment

section Ordered

open OrderedRecorder ClassicalInteraction RecorderInstrument

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ) {W : ℕ} [NeZero W]
  {U Y Ω E B : Type} [Fintype Y] [Fintype Ω] [Fintype E] [Fintype B]
  (clock : SourceClock (A I.wire f) n) (active : Active (A I.wire f) n)
  (initial : Fin ((A I.wire f).copies.count n) → U)
  (source : Fin ((A I.wire f).copies.count n) → Transcript → C.Control → Instrument Y C.memory)
  (save : Fin ((A I.wire f).copies.count n) → Y → U)
  (root : Fin ((A I.wire f).copies.count n) → Transcript → Message → C.Control → U → Plan Ω E B C.memory)
  (decode : B → Option (Bits (F.width n)))
  (i : Fin ((A I.wire f).copies.count n)) (L : InstrumentReflection.Implementation C)
  (negate : Bool) (positive : 1 ≤ n)

private abbrev ordered := recording (F := F) (A I.wire f) n (W := W) clock active initial source save root decode

theorem orderedExperiment_eq (enabled : active i = true) :
    OrderedFresh.orderedExperiment I f C R n (W := W) clock active initial source save root decode i L negate positive =
      OrderedFresh.experiment I f (ordered I f C n clock active initial source save root decode) R n i
        (OrderedTarget.choose n (W := W) (U := U) I f) active Memory.lists L negate positive := by
  unfold OrderedFresh.orderedExperiment OrderedFresh.experiment
  rw [OrderedTarget.emission_at_mask (F := F) (A I.wire f) n (W := W) clock active initial source save root decode i enabled]

end Ordered

end
end OwfCommit.UnreadCoins
