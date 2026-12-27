import OwfCommit.Opening.OpenedRecursion

/-! Chronological first-opening likelihoods at the actual receiver history. -/
namespace OwfCommit.OpeningLikelihood

open ClassicalInteraction InteractiveHashing NativeHonestTree TwoPhaseReplay
open OpenedRecursion
open scoped Classical

noncomputable section

variable {messages : Finset Message}

theorem wireMass_append (Q : ReplyPolicy messages) (pre a b : Transcript) :
    wireMass Q pre (a ++ b) = wireMass Q pre a * wireMass Q (pre ++ a) b := by
  induction a generalizing pre with
  | nil => simp [wireMass]
  | cons hd tl ih =>
    obtain ⟨sent,reply⟩ := hd
    simp only [List.cons_append, wireMass, ih, mul_assoc, List.append_assoc, List.nil_append]

theorem wireMass_nonneg (Q : ReplyPolicy messages) (pre t : Transcript) : 0 ≤ wireMass Q pre t := by
  induction t generalizing pre with
  | nil => exact zero_le_one
  | cons hd tl ih => exact mul_nonneg (replyMass_range Q pre hd.1 hd.2).1 (ih _)

/-- A complete weighted prefix has the receiver likelihood of its actual
wire. A path that stops early carries zero completed mass. -/
theorem weightedPrefix_suffix (Q : ReplyPolicy messages) (send : Transcript → Message) (k : ℕ)
    (pre : Transcript) (path : ReplyPath (↥messages) k) :
    ∃ w : Transcript, (weightedPrefix Q send k pre path).1 = pre ++ w ∧ w.length ≤ k ∧
      (weightedPrefix Q send k pre path).2 = if w.length = k then wireMass Q pre w else 0 := by
  induction k generalizing pre with
  | zero => exact ⟨[], by simp [weightedPrefix], le_rfl, rfl⟩
  | succ k ih =>
    change Option (↥messages × ReplyPath (↥messages) k) at path
    rcases path with _ | ⟨reply, rest⟩
    · exact ⟨[], by simp [weightedPrefix], by simp, rfl⟩
    · let e := (send pre,reply.val)
      obtain ⟨w, history,len,mass⟩ := ih (pre ++ [e]) rest
      refine ⟨e::w, ?_, Nat.succ_le_succ len, ?_⟩
      · simpa only [weightedPrefix, List.append_assoc, List.singleton_append, e] using history
      · have row : replyMass Q pre (send pre) reply.val = Q.transition pre (send pre) (some reply) := by
          simp only [replyMass, dite_eq_left reply.property, Subtype.eta]
        simp only [e] at mass
        simp only [weightedPrefix, e, mass, List.length_cons, Nat.succ.injEq, wireMass, row, mul_ite, mul_zero]

theorem weightedPrefix_full (Q : ReplyPolicy messages) (send : Transcript → Message) (k : ℕ)
    (pre : Transcript) (path : ReplyPath (↥messages) k) (wire : Transcript)
    (same : (weightedPrefix Q send k pre path).1 = pre ++ wire) (len : wire.length = k) :
    (weightedPrefix Q send k pre path).2 = wireMass Q pre wire := by
  obtain ⟨w, transcript,_,mass⟩ := weightedPrefix_suffix Q send k pre path
  have eq : w = wire := List.append_cancel_left (transcript.symm.trans same)
  subst wire
  simpa only [len, ite_true] using mass

/-- One chronological job's opening and its exact preceding global view. -/
structure Slice where
  id : ℕ
  spec : NodeSpec
  opening : NodeOpening spec

def Slice.wire (s : Slice) : Transcript := exchanges 0 s.opening.wire

def Slice.record (s : Slice) : HonestOpening.NodeRecord :=
  ⟨encodeFrom 0 s.opening.wire, List.ofFn s.opening.index, List.ofFn s.opening.seed, s.spec.hashWidth⟩

def Slice.done (s : Slice) : Done := ⟨s.id,s.record⟩

theorem Slice.decoded (s : Slice) :
    decodeFrom s.spec.challenges s.spec.outputWidth 0 s.record.transcript = some s.opening.wire ∧
    decodeBits s.spec.outputWidth s.record.index = some s.opening.index ∧
    decodeBits s.spec.seedWidth s.record.seed = some s.opening.seed := by
  simp [Slice.record]

/-- The next job sees precisely the preceding global wire, including the last
acknowledgment of every already completed job. -/
def Follows (pre : Transcript) : List Slice → Prop
  | [] => True
  | s::ss => s.opening.preceding = pre ∧ Follows (pre ++ s.wire) ss

theorem preceding_eq {pre : Transcript} {slices : List Slice} (chain : Follows pre slices)
    (i : Fin slices.length) :
    slices[i].opening.preceding = pre ++ ((slices.take i.val).flatMap Slice.wire) := by
  induction slices generalizing pre with
  | nil => exact Fin.elim0 i
  | cons s ss ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change s.opening.preceding = pre ++ ([] : Transcript)
      simpa using chain.1
    · change ss[j].opening.preceding = pre ++ ((s::ss).take j.val.succ).flatMap Slice.wire
      simpa only [List.take_succ_cons, List.flatMap_cons, List.append_assoc]
        using ih chain.2 j

def lookupSlice (slices : List Slice) (id : ℕ) : Option Slice := slices.find? (fun s => s.id == id)

def precedingAt (pre : Transcript) (slices : List Slice) (id : ℕ) : Transcript :=
  ((lookupSlice slices id).map fun s => s.opening.preceding).getD pre

theorem precedingAt_of_slice {pre : Transcript} {slices : List Slice} {id : ℕ} {s : Slice}
    (h : lookupSlice slices id = some s) : precedingAt pre slices id = s.opening.preceding := by
  simp [precedingAt, h]

theorem wireMass_slices (Q : ReplyPolicy messages) {pre : Transcript} {slices : List Slice}
    (chain : Follows pre slices) :
    wireMass Q pre (slices.flatMap Slice.wire) =
      (slices.map fun s => wireMass Q s.opening.preceding s.wire).prod := by
  induction slices generalizing pre with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨same, rest⟩ := chain
    simp only [List.flatMap_cons, List.map_cons, List.prod_cons, wireMass_append, same, ih rest]

theorem wireMass_slice_pos (Q : ReplyPolicy messages) {pre : Transcript} {slices : List Slice}
    (chain : Follows pre slices) (positive : 0 < wireMass Q pre (slices.flatMap Slice.wire))
    {s : Slice} (member : s ∈ slices) : 0 < wireMass Q s.opening.preceding s.wire := by
  induction slices generalizing pre with
  | nil => simp at member
  | cons u us ih =>
    obtain ⟨same, rest⟩ := chain
    rw [List.flatMap_cons, wireMass_append] at positive
    rcases List.mem_cons.mp member with rfl | mem
    · rw [same]
      exact pos_of_mul_pos_left positive (wireMass_nonneg Q _ _)
    · exact ih rest (pos_of_mul_pos_right positive (wireMass_nonneg Q _ _)) mem

structure Chronology (pre : Transcript) (jobs : List Job) (start : List Done) (wire : Transcript) (final : List Done) where
  slices : List Slice
  ordered : Follows pre slices
  transcript : slices.flatMap Slice.wire = wire
  specs : slices.map (fun s => (s.id,s.spec)) = jobs.map (fun j => (j.id,j.spec))
  records : final = start ++ slices.map Slice.done

/-- A native completion supplies all job blocks in the original schedule
order, independently of how the opening tree is later traversed. -/
theorem authentic_chronology {jobs : List Job} {start final : List Done} {wire : Transcript}
    (pre : Transcript) (a : Authentic jobs start wire final) : Nonempty (Chronology pre jobs start wire final) := by
  induction a generalizing pre with
  | empty log => exact ⟨⟨[], trivial, rfl, rfl, by simp⟩⟩
  | @next j jobs done tail final input t read complete rest ih =>
    let s : Slice := ⟨j.id,j.spec,⟨j.seed,t,privateIndex (m := j.spec.challenges) (j.spec.label input j.seed),pre⟩⟩
    have hs : s.done = ⟨j.id,j.spec.record input j.seed t⟩ := rfl
    obtain ⟨C⟩ := ih (pre ++ s.wire)
    refine ⟨⟨s :: C.slices, ⟨rfl,C.ordered⟩, ?_, ?_, ?_⟩⟩
    · exact congrArg (s.wire ++ ·) C.transcript
    · exact congrArg ((j.id,j.spec) :: ·) C.specs
    · calc
        _ = (done ++ [⟨j.id,j.spec.record input j.seed t⟩]) ++ C.slices.map Slice.done := C.records
        _ = _ := by simp only [List.map_cons, hs, List.append_assoc, List.singleton_append]

theorem Chronology.weight (Q : ReplyPolicy messages) {pre : Transcript} {jobs : List Job}
    {start final : List Done} {wire : Transcript} (C : Chronology pre jobs start wire final) :
    wireMass Q pre wire = (C.slices.map fun s => wireMass Q s.opening.preceding s.wire).prod := by
  exact (congrArg (wireMass Q pre) C.transcript.symm).trans (wireMass_slices Q C.ordered)

theorem Chronology.weightedPrefix (Q : ReplyPolicy messages) {pre : Transcript} {jobs : List Job}
    {start final : List Done} {wire : Transcript} (C : Chronology pre jobs start wire final)
    (send : Transcript → Message) (k : ℕ) (path : ReplyPath (↥messages) k)
    (same : (TwoPhaseReplay.weightedPrefix Q send k pre path).1 = pre ++ wire) (len : wire.length = k) :
    (TwoPhaseReplay.weightedPrefix Q send k pre path).2 =
      (C.slices.map fun s => wireMass Q s.opening.preceding s.wire).prod :=
  (weightedPrefix_full Q send k pre path wire same len).trans (C.weight Q)

theorem Chronology.positive (Q : ReplyPolicy messages) {pre : Transcript} {jobs : List Job}
    {start final : List Done} {wire : Transcript} (C : Chronology pre jobs start wire final)
    (positive : 0 < wireMass Q pre wire) {s : Slice} (member : s ∈ C.slices) :
    0 < wireMass Q s.opening.preceding s.wire :=
  wireMass_slice_pos Q C.ordered (C.transcript.symm ▸ positive) member

private theorem lookup_of_unique {slices : List Slice} (unique : (slices.map Slice.id).Nodup)
    {s : Slice} (member : s ∈ slices) : lookupSlice slices s.id = some s := by
  induction slices with
  | nil => simp at member
  | cons u us ih =>
    rcases List.mem_cons.mp member with rfl | mem
    · simp [lookupSlice]
    · obtain ⟨fresh, keys⟩ := List.nodup_cons.mp unique
      have ne : u.id ≠ s.id := fun eq => fresh (List.mem_map.mpr ⟨s,mem,eq.symm⟩)
      simpa [lookupSlice, List.find?_cons, ne] using ih keys mem

private theorem findNode_slice (slices : List Slice) (id : ℕ) :
    findNode (slices.map Slice.done) id = (lookupSlice slices id).map Slice.done := by
  induction slices with
  | nil => rfl
  | cons s ss ih =>
    by_cases same : s.id = id
    · simp [lookupSlice, findNode, Slice.done, same]
    · simpa [lookupSlice, findNode, Slice.done, same] using ih

/-- With the public distinct job IDs, looking up an authentic opening by ID
recovers its spec, recorded data, and chronological position. -/
theorem Chronology.lookup {pre : Transcript} {jobs : List Job} {final : List Done} {wire : Transcript}
    (C : Chronology pre jobs [] wire final) (unique : (jobs.map Job.id).Nodup) {j : Job} (job : j ∈ jobs) :
    ∃ s ∈ C.slices, s.id = j.id ∧ s.spec = j.spec ∧ lookupSlice C.slices j.id = some s ∧
      findNode final j.id = some s.done := by
  have key : (j.id,j.spec) ∈ C.slices.map (fun s => (s.id,s.spec)) := by
    rw [C.specs]
    exact List.mem_map.mpr ⟨j,job,rfl⟩
  obtain ⟨s,member,same⟩ := List.mem_map.mp key
  have ids : C.slices.map Slice.id = jobs.map Job.id := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) C.specs
  have hs : s.id = j.id := congrArg Prod.fst same
  have found : lookupSlice C.slices j.id = some s := hs ▸ lookup_of_unique (ids.symm ▸ unique) member
  refine ⟨s,member,hs,congrArg Prod.snd same,found,?_⟩
  simp only [C.records, List.nil_append, findNode_slice, found, Option.map_some]

theorem Chronology.positive_lookup (Q : ReplyPolicy messages) {pre : Transcript} {jobs : List Job}
    {final : List Done} {wire : Transcript} (C : Chronology pre jobs [] wire final)
    (positive : 0 < wireMass Q pre wire) (unique : (jobs.map Job.id).Nodup) {j : Job} (job : j ∈ jobs) :
    ∃ s : Slice, s.id = j.id ∧ s.spec = j.spec ∧
      precedingAt pre C.slices j.id = s.opening.preceding ∧
      findNode final j.id = some s.done ∧ 0 < wireMass Q s.opening.preceding s.wire := by
  obtain ⟨s,member,id,spec,found,done⟩ := C.lookup unique job
  exact ⟨s,id,spec,precedingAt_of_slice found,done,C.positive Q positive member⟩

section Opened

open ThresholdParameters SourceHiding NativeNodeHiding
open RecursiveHiding (thresholdAt)

variable {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
  (roots : ℕ) (normal : output n 0 < n)

/-- Each opened node contributes its own receiver factor, evaluated at its
globally preceding wire, irrespective of where that node sits in the tree. -/
def replyLikelihood (Q : ReplyPolicy messages) : {l : ℕ} → Opening A roots normal l → ℝ
  | _, .leaf _ node => wireMass Q node.preceding (exchanges 0 node.wire)
  | _, .parent ch node => wireMass Q node.preceding (exchanges 0 node.wire) * ∏ i, replyLikelihood Q (ch i)

/-- The original tape weights and record constraints after extracting the
receiver's scalar likelihood of the fixed public opening. -/
def recordPrior : {l : ℕ} → Opening A roots normal l → Tape A roots normal l → ℝ
  | _, .leaf y node => fun x =>
    let S := source A roots normal false
    (if f x.1 = y ∧ S.localRun (paddedImage f x.1) node.seed (exchanges 0 node.wire) = .complete node.wire ∧
        privateIndex (m := S.challenges) (S.label (paddedImage f x.1) node.seed) = node.index
      then 1 / Fintype.card (Bits S.seedWidth) / (2 : ℝ)^n else 0) /
      Fintype.card (Bits (source A roots normal true).seedWidth)
  | l+1, .parent ch node => fun x =>
    let S := internal n l (thresholdAt A l) false
    let y := NativeTargetHash.pack (fun i => (ch i).index A roots normal)
    ((if S.localRun y node.seed (exchanges 0 node.wire) = .complete node.wire ∧
        privateIndex (m := S.challenges) (S.label y node.seed) = node.index
      then 1 / (Fintype.card (Bits S.seedWidth) : ℝ) else 0) * ∏ i, recordPrior (ch i) (x.1 i)) /
      Fintype.card (Bits (internal n l (thresholdAt A l) true).seedWidth)

/-- In a fixed opening the original receiver likelihood is a single factor
on the compatible tape law. Acknowledgments already lie inside the factor. -/
theorem opened_factor (Q : ReplyPolicy messages) {l : ℕ} (o : Opening A roots normal l)
    (x : Tape A roots normal l) : opened A roots normal Q o x =
      replyLikelihood A roots normal Q o * recordPrior A roots normal o x := by
  induction o with
  | leaf y node =>
    change leafWeight A roots normal Q y node x.1 / _ = _
    rw [leafWeight_actual A roots normal Q y node x.1]
    simp only [recordPrior, replyLikelihood]
    split_ifs <;> first | contradiction | ring
  | @parent l ch node ih =>
    change parentWeight A roots normal Q ch node x.1 / _ = _
    unfold parentWeight parentOpeningWeight
    simp only [recordPrior, replyLikelihood]
    have product : (∏ i, opened A roots normal Q (ch i) (x.1 i)) =
        (∏ i, replyLikelihood A roots normal Q (ch i)) * (∏ i, recordPrior A roots normal (ch i) (x.1 i)) := by
      simp_rw [ih, Finset.prod_mul_distrib]
    rw [product]
    split_ifs <;> first | contradiction | ring

theorem normalize_opened (Q : ReplyPolicy messages) {l : ℕ} (o : Opening A roots normal l)
    (positive : 0 < replyLikelihood A roots normal Q o) :
    NativeNodeHiding.normalize (opened A roots normal Q o) = NativeNodeHiding.normalize (recordPrior A roots normal o) := by
  funext x
  unfold NativeNodeHiding.normalize
  simp_rw [opened_factor A roots normal Q o]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ positive.ne']

/-- The opening tree may be traversed in a different order from the native
first phase. The public IDs still refer to the same chronological slices. -/
def openingSlices : {l : ℕ} → ℕ → Opening A roots normal l → List Slice
  | _, start, .leaf _ node => [⟨start,source A roots normal false,node⟩]
  | l+1, start, .parent ch node =>
    ⟨start,internal n l (thresholdAt A l) false,node⟩ ::
      (List.ofFn fun i : Fin 7 => openingSlices (start + 1 + i.val * subtreeSize l) (ch i)).flatten

theorem replyLikelihood_slices (Q : ReplyPolicy messages) {l : ℕ} (start : ℕ) (o : Opening A roots normal l) :
    replyLikelihood A roots normal Q o =
      ((openingSlices A roots normal start o).map (fun s => wireMass Q s.opening.preceding s.wire)).prod := by
  induction o generalizing start with
  | leaf => simp [replyLikelihood, openingSlices, Slice.wire]
  | parent ch node ih =>
    simp only [replyLikelihood, openingSlices, List.map_cons, List.prod_cons, Slice.wire]
    congr 1
    rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro i _
    exact ih i _

/-- Matching chronological and tree slices by permutation preserves the
likelihood even when descendants are separated by other source jobs. -/
theorem wireMass_tree (Q : ReplyPolicy messages) {l : ℕ} {pre : Transcript} {slices : List Slice}
    (chain : Follows pre slices) (start : ℕ) (o : Opening A roots normal l)
    (same : slices.Perm (openingSlices A roots normal start o)) :
    wireMass Q pre (slices.flatMap Slice.wire) = replyLikelihood A roots normal Q o := by
  rw [wireMass_slices Q chain, replyLikelihood_slices A roots normal Q start o]
  exact (same.map (fun s => wireMass Q s.opening.preceding s.wire)).prod_eq

end Opened

end
end OwfCommit.OpeningLikelihood
