import OwfCommit.Binding.SecondPhase.SecondTreeCover
import OwfCommit.Binding.SecondPhase.SecondParentCount

/-! Completed second-phase candidate lists persist on the native postorder
wire; each scheduled node reads exactly its own local job. -/
namespace OwfCommit.SecondTreeSlices

open InteractiveHashing NativeTape.Reader NativeHonestTree NativeTreeProtocol
open NativeSenderOpening TwoPhaseCommitment SecondTreeCover SecondThresholdEvent
open HonestOpening (NodeRecord)
open SubtreeTupleLaw ParentCountingLaw
open scoped Classical

open private OwfCommit.TreeCandidates.slices OwfCommit.TreeCandidates.slices_append
  OwfCommit.TreeCandidates.slices_take OwfCommit.TreeCandidates.slices_ids
  OwfCommit.TreeCandidates.find_id from OwfCommit.Recording.Coverage.TreeCandidates
open private OwfCommit.SecondTreeCover.order_ids OwfCommit.SecondTreeCover.leafWords_pad from OwfCommit.Binding.SecondPhase.SecondTreeCover
open private OwfCommit.WireSerialization.expand_of_compress from OwfCommit.Binding.WireSerialization
open private OwfCommit.SubtreeTupleLaw.clock_append from OwfCommit.Trees.SubtreeTupleLaw
open private OwfCommit.GuardedJobIH.bind_supported from OwfCommit.Binding.GuardedJobIH

noncomputable section

/-- The candidate list reads only the second jobs of its subtree. -/
theorem candidates_congr {a b : ℕ → Option Transcript} (outside : List ℕ → ℕ)
    (light : Message → Prop) (leaf : Message → Transcript → Finset Message)
    (sub : Shape) (path : List ℕ) (first : FirstTree)
    (same : ∀ id ∈ (secondOrder sub).map Prod.fst, a id = b id) :
    candidates a outside light leaf sub path first = candidates b outside light leaf sub path first := by
  induction sub generalizing path first with
  | source id p q =>
    cases first with
    | leaf r y => simp [candidates,same id (by simp [secondOrder])]
    | parent => rfl
  | parent id p q m children ih =>
    cases first with
    | leaf => rfl
    | parent r k opened =>
      have root : a id = b id := same id (by simp [secondOrder])
      have kids (j : Fin m) (f : FirstTree) :
          candidates a outside light leaf (children j) (path ++ [j.val]) f =
            candidates b outside light leaf (children j) (path ++ [j.val]) f := by
        apply ih j
        intro key inside
        obtain ⟨job,mem,rfl⟩ := List.mem_map.mp inside
        apply same
        exact List.mem_map.mpr ⟨job,List.mem_append_left _
          (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,mem⟩),rfl⟩
      by_cases h : m = k
      · subst k
        simp [candidates,root,kids]
      · simp [candidates,h]

private theorem slices_frozen (jobs : Jobs) (past tail : Transcript) (done : clock jobs ≤ past.length) :
    OwfCommit.TreeCandidates.slices jobs (past ++ tail) = OwfCommit.TreeCandidates.slices jobs past := by
  rw [← OwfCommit.TreeCandidates.slices_take jobs (past ++ tail),
    List.take_append_of_le_length done, OwfCommit.TreeCandidates.slices_take]

/-- No later public row can change the slice of a completed scheduled job. -/
theorem nodeWire_append (layout : Shape) (prior later : Jobs) (part : secondOrder layout = prior ++ later)
    (past tail : Transcript) (done : clock prior ≤ past.length)
    {id : ℕ} (belongs : id ∈ prior.map Prod.fst) :
    nodeWire layout (past ++ tail) id = nodeWire layout past id := by
  simp only [nodeWire,part,OwfCommit.TreeCandidates.slices_append,List.find?_append,
    slices_frozen _ _ _ done]
  have front : id ∈ (OwfCommit.TreeCandidates.slices prior past).map Prod.fst := by
    rw [OwfCommit.TreeCandidates.slices_ids]
    exact belongs
  obtain ⟨entry,mem,eq⟩ := List.mem_map.mp front
  cases found : (OwfCommit.TreeCandidates.slices prior past).find? (fun x => x.1 == id) with
  | none =>
    have absent := List.find?_eq_none.mp found entry mem
    simp [eq] at absent
  | some hit => rfl

/-- At a particular scheduled ID the slicer uses exactly its local clock
range, including any malformed transcript. -/
theorem nodeWire_at_job (layout : Shape) (keys : layout.ids.Nodup) (prior later : Jobs) (id : ℕ)
    (N : NodeSpec) (part : secondOrder layout = prior ++ (id,N) :: later) (t : Transcript) :
    nodeWire layout t id = TreeCandidates.compress ((t.drop (clock prior)).take N.rounds) := by
  let rows := OwfCommit.TreeCandidates.slices (secondOrder layout) t
  have unique : (rows.map Prod.fst).Nodup := by
    rw [OwfCommit.TreeCandidates.slices_ids]
    exact (OwfCommit.SecondTreeCover.order_ids _).nodup_iff.mpr keys
  have place : (id,TreeCandidates.compress ((t.drop (clock prior)).take N.rounds)) ∈ rows := by
    change _ ∈ OwfCommit.TreeCandidates.slices (secondOrder layout) t
    rw [part,OwfCommit.TreeCandidates.slices_append]
    exact List.mem_append_right _ List.mem_cons_self
  unfold nodeWire
  rw [OwfCommit.TreeCandidates.find_id rows unique place]
  rfl

/-- The parent's descendant jobs form consecutive child postorder blocks. -/
abbrev childJobs {m : ℕ} (children : Fin m → Shape) (j : Fin m) : Jobs := secondOrder (children j)
abbrev childBlock {m : ℕ} (children : Fin m → Shape) : Jobs := (List.ofFn (childJobs children)).flatten

theorem split_child {outer : Shape} {m id : ℕ} {p q : NodeSpec} (children : Fin m → Shape)
    (prior later : Jobs)
    (part : secondOrder outer = prior ++ secondOrder (.parent id p q m children) ++ later) (a : Fin m) :
    secondOrder outer = (prior ++ beforeChild (childJobs children) a) ++ secondOrder (children a) ++
      (afterChild (childJobs children) a ++ (id,q) :: later) := by
  rw [part,secondOrder,← child_cut (childJobs children) a,throughChild_eq]
  simp only [childJobs,List.append_assoc,List.singleton_append]

theorem split_parent {outer : Shape} {m id : ℕ} {p q : NodeSpec} (children : Fin m → Shape)
    (prior later : Jobs)
    (part : secondOrder outer = prior ++ secondOrder (.parent id p q m children) ++ later) :
    secondOrder outer = (prior ++ childBlock children) ++ (id,q) :: later := by
  simpa [secondOrder,List.append_assoc] using part

section Native

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n)) (slack : ℕ)
private abbrev A := ProtocolGrid.schedule K f
private abbrev layout := SourceCompletion.shape K f n normal i
private abbrev R := ExchangeGrammar.rule K f

/-- Use precisely the same phase-two clock as the guarded job interpreter. -/
abbrev clockAt (prior : Jobs) := SecondJobGuard.start K f n i prior

theorem clockAt_append (prior later : Jobs) :
    clockAt K f n i (prior ++ later) = clockAt K f n i prior + clock later := by
  simp only [clockAt,SecondJobGuard.start,OwfCommit.SubtreeTupleLaw.clock_append,Nat.add_assoc]

/-- Public wire from the acknowledged first opening onward. -/
def phaseWire (t : Transcript) : Transcript := t.drop (clockAt K f n i [])

theorem phaseWire_take (t : Transcript) :
    (phaseWire K f n i t).take ((A K f).secondRounds n) =
      CopySetup.secondPart (r₁ := (A K f).firstRounds n) (r₂ := (A K f).secondRounds n)
        ((A K f).copies.readCopy n t i) := by
  let off := i.val * (A K f).copies.span n
  let header := (A K f).firstRounds n + 3
  let seconds := (A K f).secondRounds n
  have fit : seconds ≤ (A K f).copies.span n - header := by
    change seconds ≤ header + seconds + 1 - header
    omega
  change (t.drop (off + header)).take seconds =
    ((((t.drop off).take ((A K f).copies.span n)).drop header).take seconds)
  rw [List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left fit]

/-- The light-fiber predicate at this native public bucket and slack. -/
def lightAt (y : Message) : Prop :=
  ∃ value : Bits (d n), ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value = y ∧
    ((Finset.univ.filter fun x => f n x = value).card : ℝ) <
      (2 : ℝ)^n / 2^(MaskCandidates.cut K f n normal i slack)

/-- Read the fixed first subtree against the actual second-phase public row. -/
def wordsAt (child : Shape) (path : List ℕ) (first : FirstTree) (t : Transcript) : Finset Message :=
  candidates (nodeWire (layout K f n normal i) (phaseWire K f n i t))
    (TreeCandidates.allowed K f n normal i) (lightAt K f n normal i slack)
    (leafWords K f n normal i) child path first

private theorem native_keys : (layout K f n normal i).ids.Nodup := by
  unfold layout SourceCompletion.shape ExchangeGrammar.shapeAt ThresholdParameters.tree
  exact Shape.thresholdTree_ids_nodup _ _ _ _

/-- The whole-subtree score agrees with the checked-opening cover's exact
second-part slice, even if more copies have already been transmitted. -/
theorem wordsAt_root (I : PublicHashKey.Index F) (same : I.wire = K) (first : FirstTree) (t : Transcript) :
    wordsAt K f n normal i slack (layout K f n normal i) [] first t =
      rootWords I f n (same.symm ▸ normal) (same.symm ▸ i) slack first
        (CopySetup.secondPart (r₁ := (A K f).firstRounds n) (r₂ := (A K f).secondRounds n)
          ((A K f).copies.readCopy n t i)) := by
  cases same
  unfold wordsAt rootWords
  rw [← phaseWire_take]
  apply candidates_congr
  intro id _
  unfold nodeWire
  have rounds : clock (secondOrder (layout I.wire f n normal i)) = (A I.wire f).secondRounds n :=
    (ExchangeGrammar.grammarAt I.wire f n ((ProtocolGrid.normal_iff I.wire f n).mp normal)
      ((A I.wire f).copies.pair n i).1 ((A I.wire f).copies.pair n i).2).1.2
  rw [← rounds,OwfCommit.TreeCandidates.slices_take]

private theorem job_slice (prior later : Jobs) (id : ℕ) (N : NodeSpec)
    (part : secondOrder (layout K f n normal i) = prior ++ (id,N) :: later) (t : Transcript) :
    nodeWire (layout K f n normal i) (phaseWire K f n i t) id =
      TreeCandidates.compress ((t.drop (clockAt K f n i prior)).take N.rounds) := by
  rw [nodeWire_at_job _ (native_keys K f n normal i) _ _ _ _ part,phaseWire,List.drop_drop]
  congr 3

open PrivateStopping (Recording Row)

theorem wordsAt_append (child : Shape) (path : List ℕ) (first : FirstTree)
    (prior later : Jobs) (part : secondOrder (layout K f n normal i) = prior ++ later)
    (complete : ∀ id ∈ (secondOrder child).map Prod.fst, id ∈ prior.map Prod.fst)
    (past tail : Transcript) (done : clockAt K f n i prior ≤ past.length) :
    wordsAt K f n normal i slack child path first (past ++ tail) =
      wordsAt K f n normal i slack child path first past := by
  have start : clockAt K f n i [] + clock prior ≤ past.length := by
    rw [← clockAt_append K f n i [] prior, List.nil_append]
    exact done
  have available : clock prior ≤ (phaseWire K f n i past).length := by
    rw [phaseWire,List.length_drop]
    omega
  have after : phaseWire K f n i (past ++ tail) = phaseWire K f n i past ++ tail := by
    unfold phaseWire
    rw [List.drop_append,Nat.sub_eq_zero_of_le (by omega : clockAt K f n i [] ≤ past.length), List.drop_zero]
  unfold wordsAt
  rw [after]
  apply candidates_congr
  intro id belongs
  exact nodeWire_append _ _ _ part _ _ available (complete id belongs)

/-- Each supported child completion retains its list at the end of the later
siblings, with actual entry and exit clocks for the full selected copy. -/
theorem child_retains {C : Circuit} (D : Recording C) {m id : ℕ} (P Q : NodeSpec)
    (children : Fin m → Shape) (path : List ℕ) (opened : Fin m → FirstTree)
    (prior later : Jobs)
    (part : secondOrder (layout K f n normal i) =
      prior ++ secondOrder (.parent id P Q m children) ++ later)
    (p : Option (Row D))
    (atStart : ∀ x, p = some x → x.transcript.length = clockAt K f n i prior)
    (a : Fin m) {mid last : Row D}
    (reach : some mid ∈ (freshJobs D (R K f) n (throughChild (childJobs children) a)
      (clockAt K f n i prior) p).support)
    (finish : some last ∈ (freshJobs D (R K f) n (afterChild (childJobs children) a)
      (clockAt K f n i prior + clock (throughChild (childJobs children) a)) (some mid)).support) :
    wordsAt K f n normal i slack (children a) (path ++ [a.val]) (opened a) mid.transcript =
      wordsAt K f n normal i slack (children a) (path ++ [a.val]) (opened a) last.transcript := by
  let prefixJobs := prior ++ throughChild (childJobs children) a
  let suffixJobs := afterChild (childJobs children) a ++ (id,Q) :: later
  have split : secondOrder (layout K f n normal i) = prefixJobs ++ suffixJobs := by
    rw [split_child children prior later part a]
    simp only [prefixJobs,suffixJobs,throughChild_eq,List.append_assoc,childJobs]
  have complete (key : ℕ) (belongs : key ∈ (secondOrder (children a)).map Prod.fst) :
      key ∈ prefixJobs.map Prod.fst := by
    simp only [prefixJobs,throughChild_eq,List.map_append,List.mem_append]
    exact Or.inr (Or.inr belongs)
  obtain ⟨old,tail,was,history,_,length⟩ := freshJobs_extension D (R K f) n _ _ reach
  have done : clockAt K f n i prefixJobs ≤ mid.transcript.length := by
    rw [history,List.length_append,atStart old was,length]
    exact (clockAt_append K f n i prior _).le
  obtain ⟨entry,suffix,eq,lastWire,_,_⟩ := freshJobs_extension D (R K f) n _ _ finish
  obtain rfl := Option.some.inj eq
  rw [lastWire]
  exact (wordsAt_append K f n normal i slack _ _ _ prefixJobs suffixJobs split complete _ _ done).symm

/-- At the parent's actual job, each child is read from the entry row and
only the parent's new triangular slice is read from the exit row. -/
theorem parent_at_job {m id : ℕ} (P Q : NodeSpec) (children : Fin m → Shape)
    (path : List ℕ) (record : NodeRecord) (opened : Fin m → FirstTree)
    (prior later : Jobs)
    (part : secondOrder (layout K f n normal i) =
      prior ++ secondOrder (.parent id P Q m children) ++ later)
    (past out : Transcript)
    (atClock : clockAt K f n i (prior ++ childBlock children) ≤ past.length)
    (history : past <+: out) :
    wordsAt K f n normal i slack (.parent id P Q m children) path (.parent record m opened) out =
      SecondParentCount.words (fun a => (secondSpec (children a)).outputWidth) Q
        (keepChildren (TreeCandidates.allowed K f n normal i) (lightAt K f n normal i slack) children path opened)
        (fun a => wordsAt K f n normal i slack (children a) (path ++ [a.val]) (opened a) past)
        ((out.drop (clockAt K f n i (prior ++ childBlock children))).take Q.rounds) := by
  have job := split_parent children prior later part
  let partWire := (out.drop (clockAt K f n i (prior ++ childBlock children))).take Q.rounds
  let widths := fun a => (secondSpec (children a)).outputWidth
  let keep := keepChildren (TreeCandidates.allowed K f n normal i) (lightAt K f n normal i slack) children path opened
  let lists := fun a => wordsAt K f n normal i slack (children a) (path ++ [a.val]) (opened a) out
  have reads : wordsAt K f n normal i slack (.parent id P Q m children) path (.parent record m opened) out =
      SecondParentCount.words widths Q keep lists partWire := by
    unfold wordsAt
    simp only [candidates,Fin.cast_eq_self,dite_true,job_slice K f n normal i _ _ _ _ job]
    rfl
  rw [reads]
  have exact_later (a : Fin m) :
      lists a = wordsAt K f n normal i slack (children a) (path ++ [a.val]) (opened a) past := by
    obtain ⟨tail,rfl⟩ := history
    apply wordsAt_append K f n normal i slack _ _ _ _ _ job ?_ _ _ atClock
    intro key belongs
    obtain ⟨childJob,hj,rfl⟩ := List.mem_map.mp belongs
    exact List.mem_map.mpr ⟨childJob,List.mem_append_right _
      (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨a,rfl⟩,hj⟩),rfl⟩
  rw [funext exact_later]

/-- A canonical second source reads the entire preimage fiber of its fixed
first image against exactly that source job's local wire. -/
theorem source_at_job (id : ℕ) (P : NodeSpec) (path : List ℕ) (record : NodeRecord) (value : Bits (d n))
    (prior later : Jobs)
    (part : secondOrder (layout K f n normal i) = prior ++
      (id,SecondSourceCount.spec (d := d n) (SecondSourceCount.bucket K f n normal i)
        ((ProtocolGrid.normal_iff K f n).mp normal)) :: later)
    (out : Transcript) :
    let Q := SecondSourceCount.spec (d := d n) (SecondSourceCount.bucket K f n normal i)
      ((ProtocolGrid.normal_iff K f n).mp normal)
    wordsAt K f n normal i slack (.source id P Q) path
        (.leaf record (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value)) out =
      SecondSourceCount.words (f n) (SecondSourceCount.bucket K f n normal i)
        ((ProtocolGrid.normal_iff K f n).mp normal) value ((out.drop (clockAt K f n i prior)).take Q.rounds) := by
  dsimp only
  rw [wordsAt,candidates,job_slice K f n normal i _ _ _ _ part]
  generalize wireEq : (out.drop (clockAt K f n i prior)).take _ = localWire
  unfold SecondSourceCount.words
  cases h : TreeCandidates.compress localWire with
  | none => rfl
  | some raw =>
    rw [Option.elim_some,OwfCommit.SecondTreeCover.leafWords_pad]
    rw [OwfCommit.WireSerialization.expand_of_compress h]
    simp [SecondSourceCount.words,h]

/-- In the genuine parent PMF, reading the subtree on every outcome yields
the locally scored parent job with its fixed entry candidate lists. -/
theorem parent_jobWords {C : Circuit} (D : Recording C) {m id : ℕ} (P Q : NodeSpec) (children : Fin m → Shape)
    (path : List ℕ) (record : NodeRecord) (opened : Fin m → FirstTree) (prior later : Jobs)
    (part : secondOrder (layout K f n normal i) =
      prior ++ secondOrder (.parent id P Q m children) ++ later)
    (p : Row D) (atClock : clockAt K f n i (prior ++ childBlock children) ≤ p.transcript.length) :
    (freshRows D (R K f) n Q.challenges Q.outputWidth 0 (clockAt K f n i (prior ++ childBlock children))
      (some p)).map (fun o => o.elim ∅ fun q => wordsAt K f n normal i slack
        (.parent id P Q m children) path (.parent record m opened) q.transcript) =
      SecondParentCount.jobWords K f n i D (prior ++ childBlock children) Q
        (fun a => (secondSpec (children a)).outputWidth)
        (keepChildren (TreeCandidates.allowed K f n normal i) (lightAt K f n normal i slack) children path opened)
        (fun a => wordsAt K f n normal i slack (children a) (path ++ [a.val]) (opened a) p.transcript) p := by
  unfold SecondParentCount.jobWords
  rw [PMF.map,PMF.map]
  apply OwfCommit.GuardedJobIH.bind_supported
  intro out seen
  rcases out with _ | q
  · rfl
  have live : some q ∈ (freshJobs D (R K f) n [(id,Q)]
      (clockAt K f n i (prior ++ childBlock children)) (some p)).support := by
    simpa only [freshJobs,PMF.bind_pure] using seen
  obtain ⟨previous,tail,prev,step,_,_⟩ := freshJobs_extension D (R K f) n _ _ live
  obtain rfl := Option.some.inj prev
  exact congrArg PMF.pure (parent_at_job K f n normal i slack P Q children path record opened
    prior later part p.transcript q.transcript atClock ⟨tail,step.symm⟩)

end Native
end
end OwfCommit.SecondTreeSlices
