import OwfCommit.Recording.Estimates.TrialWitness
import OwfCommit.Trees.SourceCompletion
import OwfCommit.Recording.Coverage.PlannedVisits

/-! Propagate protected source indices through the actual first-phase
native wires. Each parent uses its public threshold and finite IH verifier. -/
namespace OwfCommit.TreeCandidates

open NativeTape.Reader NativeHonestTree NativeTreeProtocol HonestOpening TwoPhaseCommitment
open RecordingCoverage InteractiveHashing NativeTrialCoupling
open scoped Classical
noncomputable section

/-- Compress one sender-first node wire back to the ordinary IH row-pairs
used by the lookup algorithm. -/
def compress : Transcript → Option Transcript
  | [] => some []
  | ([],row) :: (answer,[]) :: rest => (compress rest).map ((answer,row) :: ·)
  | _ => none

@[simp] theorem compress_expand (t : Transcript) : compress (expand t) = some t := by
  induction t with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨answer,row⟩ := pair
    change (compress (expand rest)).map ((answer,row) :: ·) = some ((answer,row) :: rest)
    rw [ih]
    rfl

private def slices : Jobs → Transcript → List (ℕ × Option Transcript)
  | [], _ => []
  | (id,N) :: rest, t =>
    (id,compress (t.take N.rounds)) :: slices rest (t.drop N.rounds)

/-- Select a node by native job ID, using the sources-first chronological
schedule. The result is a local compressed IH transcript. -/
def nodeWire (layout : Shape) (wire : Transcript) (id : ℕ) : Option Transcript :=
  ((slices (firstSources layout ++ firstParents layout) wire).find? (fun pair => pair.1 == id)).bind Prod.snd

private theorem slices_append (a b : Jobs) (t : Transcript) :
    slices (a++b) t = slices a t ++ slices b (t.drop (clock a)) := by
  induction a generalizing t with
  | nil => rfl
  | cons pair a ih =>
    obtain ⟨id,N⟩ := pair
    simp only [List.cons_append,slices,ih,List.drop_drop,clock,List.map_cons,List.sum_cons]

private theorem slices_take (a : Jobs) (t : Transcript) : slices a (t.take (clock a)) = slices a t := by
  induction a generalizing t with
  | nil => rfl
  | cons pair a ih =>
    obtain ⟨id,N⟩ := pair
    simp only [slices,clock,List.map_cons,List.sum_cons,List.take_take,
      Nat.min_eq_left (Nat.le_add_right _ _),List.drop_take,Nat.add_sub_cancel_left]
    congr 1
    exact ih (t.drop N.rounds)

private theorem slices_ids (a : Jobs) (t : Transcript) : (slices a t).map Prod.fst = a.map Prod.fst := by
  induction a generalizing t with
  | nil => rfl
  | cons pair a ih =>
    obtain ⟨id,N⟩ := pair
    simp only [slices,List.map_cons,ih]

/-- The source entry is already fixed at the end of the sources-first
block. Later parent wires are unnecessary for reading it. -/
theorem nodeWire_source_prefix (layout : Shape) (wire : Transcript) (id : ℕ)
    (source : id ∈ (firstSources layout).map Prod.fst) :
    nodeWire layout (wire.take (clock (firstSources layout))) id = nodeWire layout wire id := by
  have front : id ∈ (slices (firstSources layout) wire).map Prod.fst := by rw [slices_ids]; exact source
  obtain ⟨entry,member,same⟩ := List.mem_map.mp front
  unfold nodeWire
  simp only [slices_append,slices_take,List.find?_append]
  cases h : (slices (firstSources layout) wire).find? (fun x => x.1 == id) with
  | none =>
    have missing := List.find?_eq_none.mp h entry member
    simp [same] at missing
  | some result => rfl

/-- The first-phase node specification in the fixed public shape. -/
def firstSpec : Shape → NodeSpec
  | .source _ p _ | .parent _ p _ _ _ => p

/-- Build the candidate words from a public shape, its sliced node wires,
and a source list for each job ID. Tuples, indices and seeds are finite
bit vectors of the specified local widths. -/
def candidates (H : Primitives) (wire : ℕ → Option Transcript) (outside : List ℕ → ℕ)
    (saved : ℕ → Finset Message) : Shape → List ℕ → Finset Message
  | .source id p _, _ => (saved id).filter (fun w => w.length = p.outputWidth)
  | .parent id p _ arity children, path =>
    match wire id with
    | none => ∅
    | some t =>
      (Finset.univ.filter fun z : Bits p.outputWidth =>
        ∃ tuple : (j : Fin arity) → Bits (firstSpec (children j)).outputWidth,
          let childWords := (List.ofFn fun j => List.ofFn (tuple j)).flatten
          childWords.length = p.inputWidth ∧
          (∃ seed : Bits p.seedWidth,
            verifyWireLabel p.challenges p.outputWidth t (List.ofFn z)
              (List.ofFn seed ++ H.nodeHash p.hashWidth (List.ofFn seed) childWords) = true) ∧
          arity ≤ (Finset.univ.filter fun j => List.ofFn (tuple j) ∈
            candidates H wire outside saved (children j) (path ++ [j.val])).card + outside path).image List.ofFn

/-- A leaf in the checked first opening, with its public job ID and record. -/
inductive ObservedLeaf : Shape → FirstTree → ℕ → NodeRecord → Message → Prop where
  | here (id : ℕ) (p q : NodeSpec) (record : NodeRecord) (y : Message) :
    ObservedLeaf (.source id p q) (.leaf record y) id record y
  | child {arity : ℕ} (parent : ℕ) (p q : NodeSpec) (children : Fin arity → Shape)
      (record : NodeRecord) (opened : Fin arity → FirstTree) (j : Fin arity)
      {id : ℕ} {leaf : NodeRecord} {y : Message} (seen : ObservedLeaf (children j) (opened j) id leaf y) :
    ObservedLeaf (.parent parent p q arity children) (.parent record arity opened) id leaf y

theorem ObservedLeaf.label {H : Primitives} {layout : Shape} {first : FirstTree}
    {id : ℕ} {r : NodeRecord} {y : Message} (leaf : ObservedLeaf layout first id r y)
    (verified : first.verify H = true) : labelMatches H r y = true := by
  induction leaf with
  | here => exact verified
  | child id p q ch r sub j seen ih =>
    simp [FirstTree.verify] at verified
    exact ih (verified.2 j)

/-- The manuscript first formula, evaluating the supplied leaf marks on
the actual parsed first tree. Arity mismatches are rejected. -/
def formulaAt (outside : List ℕ → ℕ) (keep : ℕ → NodeRecord → Message → Prop) :
    Shape → List ℕ → FirstTree → Prop
  | .source id _ _, _, .leaf r y => keep id r y
  | .parent _ _ _ arity children, path, .parent _ arity' opened =>
    if equal : arity = arity' then
      arity ≤ (Finset.univ.filter fun j : Fin arity =>
        formulaAt outside keep (children j) (path ++ [j.val]) (opened (Fin.cast equal j))).card + outside path
    else False
  | _, _, _ => False

theorem formulaAt_mono_onLeaves (outside : List ℕ → ℕ) {keep more : ℕ → NodeRecord → Message → Prop}
    (layout : Shape) (path : List ℕ) (first : FirstTree)
    (mono : ∀ id r y, ObservedLeaf layout first id r y → keep id r y → more id r y) :
    formulaAt outside keep layout path first → formulaAt outside more layout path first := by
  induction layout generalizing path first with
  | source id p q =>
    cases first with
    | leaf r y => exact mono id r y (.here id p q r y)
    | parent => exact False.elim
  | parent id p q arity children ih =>
    cases first with
    | leaf => exact False.elim
    | parent r m opened =>
      by_cases equal : arity = m
      · subst m
        simp [formulaAt]
        intro covered
        apply covered.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)
        intro j member
        obtain ⟨_,hj⟩ := Finset.mem_filter.mp member
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ih j _ _
          (fun z rec y node => mono z rec y (.child id p q children r opened j node)) hj⟩
      · simp [formulaAt,equal]

section Wire

private abbrev Tagged := List ((ℕ × NodeSpec) × NodeRecord)

private def tagged : Shape → FirstTree → Tagged × Tagged
  | .source id p _, .leaf r _ => ([((id,p),r)],[])
  | .parent id p _ m ch, .parent r k sub =>
    if h : m = k then
      let part := fun j : Fin m => tagged (ch j) (sub (Fin.cast h j))
      ((List.ofFn fun j => (part j).1).flatten, (List.ofFn fun j => (part j).2).flatten ++ [((id,p),r)])
    else ([],[])
  | _, _ => ([],[])

private def Aligned (rows : Tagged) (jobs : Jobs) (opened : List NodeRecord) : Prop :=
  rows.map Prod.fst = jobs ∧ rows.map Prod.snd = opened ∧ ∀ r ∈ rows, r.1.2.validRecord r.2 = true

private theorem Aligned.append {a b : Tagged} {x y : Jobs} {r s : List NodeRecord}
    (left : Aligned a x r) (right : Aligned b y s) : Aligned (a++b) (x++y) (r++s) := by
  refine ⟨by simp [left.1,right.1],by simp [left.2.1,right.2.1],?_⟩
  intro z hz
  rcases List.mem_append.mp hz with leftMem | rightMem
  · exact left.2.2 z leftMem
  · exact right.2.2 z rightMem

private theorem Aligned.flatten {m : ℕ} (rows : Fin m → Tagged) (jobs : Fin m → Jobs)
    (records : Fin m → List NodeRecord) (ok : ∀ j, Aligned (rows j) (jobs j) (records j)) :
    Aligned (List.ofFn rows).flatten (List.ofFn jobs).flatten (List.ofFn records).flatten := by
  induction m with
  | zero => simp [Aligned]
  | succ m ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    exact (ok 0).append (ih (fun j => rows j.succ) (fun j => jobs j.succ) (fun j => records j.succ)
      (fun j => ok j.succ))

private theorem tagged_aligned (layout : Shape) (first : FirstTree) (ok : layout.validFirst first = true) :
    Aligned (tagged layout first).1 (firstSources layout) (NativeHonestTree.FirstTree.sources first) ∧
    Aligned (tagged layout first).2 (firstParents layout) (NativeHonestTree.FirstTree.parents first) := by
  induction layout generalizing first with
  | source id p q =>
    cases first with
    | parent => cases ok
    | leaf r y =>
      have valid := (Bool.and_eq_true_iff.mp ok).1
      exact ⟨by simp [Aligned,tagged,firstSources,NativeHonestTree.FirstTree.sources,valid],
        by simp [Aligned,tagged,firstParents,NativeHonestTree.FirstTree.parents]⟩
  | parent id p q m ch ih =>
    cases first with
    | leaf => cases ok
    | parent r k sub =>
      have same : m = k := by by_contra mismatch; simp [Shape.validFirst,mismatch] at ok
      subst k
      simp [Shape.validFirst] at ok
      have nodes (j : Fin m) := ih j (sub j) (ok.2 j)
      have self : Aligned [((id,p),r)] [(id,p)] [r] := by simp [Aligned,ok.1.1]
      constructor
      · simpa [tagged,firstSources,NativeHonestTree.FirstTree.sources] using
          Aligned.flatten _ _ _ (fun j => (nodes j).1)
      · simpa [tagged,firstParents,NativeHonestTree.FirstTree.parents] using
          (Aligned.flatten _ _ _ (fun j => (nodes j).2)).append self

private theorem expand_length (N : NodeSpec) (r : NodeRecord) (ok : N.validRecord r = true) :
    (expand r.transcript).length = N.rounds := by
  obtain ⟨_,_,_,read,decoded⟩ := N.checked_record_fields r ok
  have size {m k j : ℕ} {t : Transcript} {read : PublicTranscript m k}
      (decoded : decodeFrom m k j t = some read) : (expand t).length = 2*m := by
    induction m generalizing j t with
    | zero =>
      cases t with
      | nil => rfl
      | cons => cases decoded
    | succ m ih =>
      cases t with
      | nil => cases decoded
      | cons pair tail =>
        obtain ⟨a,b⟩ := pair
        cases a with
        | nil => cases decoded
        | cons bit rest =>
          cases rest with
          | cons => cases decoded
          | nil =>
            cases row : decodeRow (k+m) j b with
            | none => simp [decodeFrom,row] at decoded
            | some row =>
              cases step : decodeFrom m k (j+1) tail with
              | none => simp [decodeFrom,row,step] at decoded
              | some t =>
                change (expand tail).length + 1 + 1 = 2*(m+1)
                rw [ih step]
                omega
  exact size decoded

private theorem slices_aligned (rows : Tagged) (ok : ∀ z ∈ rows, z.1.2.validRecord z.2 = true) :
    slices (rows.map Prod.fst) (rows.flatMap fun z => expand z.2.transcript) =
      rows.map (fun z => (z.1.1,some z.2.transcript)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨⟨id,N⟩,r⟩ := row
    have localLen := expand_length N r (ok _ List.mem_cons_self)
    simp only [List.map_cons,List.flatMap_cons,slices]
    rw [← localLen,List.take_left,List.drop_left,compress_expand,ih]
    exact fun z hz => ok z (List.mem_cons_of_mem _ hz)

private theorem find_id {X : Type} (rows : List (ℕ × X)) (distinct : (rows.map Prod.fst).Nodup)
    {z : ℕ × X} (present : z ∈ rows) : (rows.find? fun p => p.1 == z.1) = some z := by
  induction rows with
  | nil => cases present
  | cons head tail ih =>
    rcases List.mem_cons.mp present with rfl | back
    · simp
    · have notHead : head.1 ≠ z.1 := by
        intro eq
        have absent := (List.nodup_cons.mp distinct).1
        exact absent (eq ▸ List.mem_map.mpr ⟨z,back,rfl⟩)
      simp [notHead,ih (List.nodup_cons.mp distinct).2 back]

theorem jobs_distinct (layout : Shape) (ids : layout.ids.Nodup) :
    ((firstSources layout ++ firstParents layout).map Prod.fst).Nodup := by
  let code : Bits 0 → Message := fun _ => []
  let t := (NativeTape.Reader.tree code layout).read (fun _ => false)
  have shape : shapeOf t = layout := NativeTape.Reader.tree_shape code layout _
  have metadata := firstMetadata (fun x => x) t
  rw [shape] at metadata
  have h := PlannedVisits.firstOrder_ids (t := t) (fun x => x) (by simpa only [shape] using ids)
  simpa only [Tree.firstOrder,List.map_append,← metadata.1,← metadata.2,publicJobs,List.map_map,Function.comp_def] using h

private theorem exact_wires (layout : Shape) (first : FirstTree)
    (ok : layout.validFirst first = true) (ids : layout.ids.Nodup)
    {z : (ℕ × NodeSpec) × NodeRecord} (seen : z ∈ (tagged layout first).1 ++ (tagged layout first).2) :
    nodeWire layout ((NativeHonestTree.FirstTree.records first).flatMap fun r => expand r.transcript) z.1.1 =
      some z.2.transcript := by
  obtain ⟨src,par⟩ := tagged_aligned layout first ok
  let rows := (tagged layout first).1 ++ (tagged layout first).2
  have aligned := src.append par
  have wire : rows.flatMap (fun z => expand z.2.transcript) =
      (NativeHonestTree.FirstTree.records first).flatMap (fun r => expand r.transcript) := by
    rw [NativeHonestTree.FirstTree.records,← aligned.2.1,List.flatMap_map]
  unfold nodeWire
  rw [← aligned.1,← wire,slices_aligned rows aligned.2.2]
  let values := rows.map (fun z => (z.1.1,some z.2.transcript))
  have unique : (values.map Prod.fst).Nodup := by
    have uniqueJobs : ((rows.map Prod.fst).map Prod.fst).Nodup := by rw [aligned.1]; exact jobs_distinct layout ids
    simpa only [values,List.map_map,Function.comp_def] using uniqueJobs
  have hit : (z.1.1,some z.2.transcript) ∈ values := List.mem_map.mpr ⟨z,seen,rfl⟩
  rw [find_id values unique hit]
  rfl

private theorem nested_tag {m : ℕ} (id : ℕ) (p q : NodeSpec) (ch : Fin m → Shape)
    (r : NodeRecord) (sub : Fin m → FirstTree) (j : Fin m) {z : (ℕ × NodeSpec) × NodeRecord}
    (mem : z ∈ (tagged (ch j) (sub j)).1 ++ (tagged (ch j) (sub j)).2) :
    z ∈ (tagged (.parent id p q m ch) (.parent r m sub)).1 ++
      (tagged (.parent id p q m ch) (.parent r m sub)).2 := by
  simp [tagged] at ⊢
  rcases List.mem_append.mp mem with src | par
  · exact Or.inl ⟨j,src⟩
  · exact Or.inr (Or.inl ⟨j,par⟩)

private theorem source_tag {layout : Shape} {first : FirstTree} {id : ℕ} {r : NodeRecord} {y : Message}
    (leaf : ObservedLeaf layout first id r y) : ∃ N, ((id,N),r) ∈ (tagged layout first).1 := by
  induction leaf with
  | here id p q r y => exact ⟨p,by simp [tagged]⟩
  | child parent p q ch r sub j seen ih =>
    obtain ⟨N,loc⟩ := ih
    refine ⟨N,?_⟩
    simp only [tagged,Fin.cast_refl]
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,loc⟩

private theorem record_index (layout : Shape) (first : FirstTree) (ok : layout.validFirst first = true) :
    first.index.length = (firstSpec layout).outputWidth := by
  cases layout with
  | source id p q =>
    cases first with
    | parent => cases ok
    | leaf r y => exact (p.checked_record_fields r (Bool.and_eq_true_iff.mp ok).1).2.1
  | parent id p q m ch =>
    cases first with
    | leaf => cases ok
    | parent r k sub =>
      have same : m = k := by by_contra mismatch; simp [Shape.validFirst,mismatch] at ok
      subst k
      simp [Shape.validFirst] at ok
      exact (p.checked_record_fields r ok.1.1).2.1

private theorem serialized {w : Message} {len : ℕ} (size : w.length = len) :
    ∃ x : Bits len, List.ofFn x = w := by
  let x : Bits len := fun i => w.get (Fin.cast size.symm i)
  exact ⟨x,(List.ofFn_congr size w.get).symm.trans (List.ofFn_get w)⟩

theorem record_label (H : Primitives) (compatible : H.ihLabel = NativeTreeProtocol.lookup)
    (N : NodeSpec) (r : NodeRecord) (input : Message) (ok : N.validRecord r = true)
    (eq : labelMatches H r input = true) :
    ∃ (index : Bits N.outputWidth) (seed : Bits N.seedWidth), List.ofFn index = r.index ∧ List.ofFn seed = r.seed ∧
      verifyWireLabel N.challenges N.outputWidth r.transcript (List.ofFn index)
        (List.ofFn seed ++ H.nodeHash N.hashWidth (List.ofFn seed) input) = true := by
  obtain ⟨hash,len,slen,wire,decoded⟩ := N.checked_record_fields r ok
  obtain ⟨index,indexEq⟩ := serialized len
  obtain ⟨seed,seedEq⟩ := serialized slen
  have lenT : r.transcript.length = N.challenges := by
    have size := expand_length N r ok
    simp [expand, List.length_flatMap, NodeSpec.rounds] at size
    omega
  have lookup : wireLookup N.challenges N.outputWidth r.transcript (List.ofFn index) =
      some (List.ofFn (InteractiveHashing.lookup wire index)) := by
    simp [wireLookup,decoded]
  refine ⟨index,seed,indexEq,seedEq,?_⟩
  unfold labelMatches at eq
  rw [beq_iff_eq,compatible,NativeTreeProtocol.lookup,lenT,len,← indexEq,lookup,Option.getD_some,hash] at eq
  simpa [verifyWireLabel,lookup,seedEq] using eq

private theorem candidate_mem (H : Primitives) (compatible : H.ihLabel = NativeTreeProtocol.lookup)
    (wire : ℕ → Option Transcript) (outside : List ℕ → ℕ) (saved : ℕ → Finset Message)
    (layout : Shape) (path : List ℕ) (first : FirstTree) (ok : layout.validFirst first = true)
    (verified : first.verify H = true)
    (aligned : ∀ z ∈ (tagged layout first).1 ++ (tagged layout first).2, wire z.1.1 = some z.2.transcript)
    (covered : formulaAt outside (fun id r _ => r.index ∈ saved id) layout path first) :
    first.index ∈ candidates H wire outside saved layout path := by
  induction layout generalizing path first with
  | source id p q =>
    cases first with
    | parent => cases ok
    | leaf r y =>
      have size := (p.checked_record_fields r (Bool.and_eq_true_iff.mp ok).1).2.1
      exact Finset.mem_filter.mpr ⟨covered,size⟩
  | parent id p q m ch ih =>
    cases first with
    | leaf => cases ok
    | parent r k sub =>
      have same : m = k := by by_contra mismatch; simp [Shape.validFirst,mismatch] at ok
      subst k
      simp [Shape.validFirst] at ok
      simp [FirstTree.verify] at verified
      have parentWire : wire id = some r.transcript := aligned ((id,p),r) (by simp [tagged])
      let raw := (List.ofFn fun j => (sub j).index).flatten
      obtain ⟨index,seed,encoded,_,checked⟩ := record_label H compatible p r raw ok.1.1 verified.1
      let tuple (j : Fin m) := (serialized (record_index (ch j) (sub j) (ok.2 j))).choose
      have tupleWords (j : Fin m) : List.ofFn (tuple j) = (sub j).index :=
        (serialized (record_index (ch j) (sub j) (ok.2 j))).choose_spec
      have flat : (List.ofFn fun j => List.ofFn (tuple j)).flatten = raw :=
        congrArg List.flatten (congrArg List.ofFn (funext tupleWords))
      change r.index ∈ candidates H wire outside saved (.parent id p q m ch) path
      rw [candidates,parentWire]
      apply Finset.mem_image.mpr
      refine ⟨index,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tuple,?_⟩,encoded⟩
      dsimp only
      refine ⟨by rw [flat]; simpa [raw] using ok.1.2,⟨seed,by rw [flat]; exact checked⟩,?_⟩
      simp [formulaAt] at covered
      apply covered.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)
      intro j mem
      obtain ⟨_,here⟩ := Finset.mem_filter.mp mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [tupleWords]
      exact ih j (path ++ [j.val]) (sub j) (ok.2 j) (verified.2 j)
        (fun z hz => aligned z (nested_tag id p q ch r sub j hz)) here

end Wire

section Grid

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)

private abbrev A := ProtocolGrid.schedule K f
variable (i : Fin ((A K f).copies.count n))

private abbrev shape := SourceCompletion.shape K f n normal i
private abbrev thresholds := ProtocolGrid.thresholdAt K f n ((ProtocolGrid.normal_iff K f n).mp normal) ((A K f).copies.pair n i).1

/-- The root uses beta. At a non-root internal path, the remaining height
selects the corresponding first-phase threshold from the native grid. -/
def allowed (path : List ℕ) : ℕ :=
  if path.isEmpty then (thresholds K f n normal i).2.2.val
  else if h : ThresholdParameters.depth n - path.length < ThresholdParameters.depth n then
    ((thresholds K f n normal i).2.1 ⟨_,h⟩).val else 0

def formula (keep : ℕ → NodeRecord → Message → Prop) (first : FirstTree) : Prop :=
  formulaAt (allowed K f n normal i) keep (shape K f n normal i) [] first

theorem formula_mono_onLeaves {keep more : ℕ → NodeRecord → Message → Prop} (first : FirstTree)
    (mono : ∀ id r y, ObservedLeaf (shape K f n normal i) first id r y → keep id r y → more id r y) :
    formula K f n normal i keep first → formula K f n normal i more first :=
  formulaAt_mono_onLeaves _ _ _ _ mono

private def rootMessages (wire : Transcript) (saved : ℕ → Finset Message) : Finset Message :=
  candidates ((A K f).primitives n) (nodeWire (shape K f n normal i) wire) (allowed K f n normal i) saved
    (shape K f n normal i) []

private def rootIndices (wire : Transcript) (saved : ℕ → Finset Message) : Finset (Bits ((A K f).inputPred n+1)) :=
  Finset.univ.filter (fun a => List.ofFn a ∈ rootMessages K f n normal i wire saved)

/-- Root indices before applying the mask, in the native target word width. -/
def unmasked (positive : 1 ≤ n) (wire : Transcript) (saved : ℕ → Finset Message) : Finset (Bits (F.width n)) :=
  (rootIndices K f n normal i wire saved).image (castWord (ProtocolGrid.inputWidth K f n positive))

/-- A malformed mask contributes the empty set. On a well-formed mask,
each root candidate is XORed with that very public packet. -/
def masked (positive : 1 ≤ n) (wire : Transcript) (mask : Message) (saved : ℕ → Finset Message) :
    Finset (Bits (F.width n)) :=
  match InteractiveHashing.decodeBits ((A K f).inputPred n+1) mask with
  | none => ∅
  | some p => (rootIndices K f n normal i wire saved).image
      (fun a => castWord (ProtocolGrid.inputWidth K f n positive) (maskString a p))

@[simp] theorem masked_bad (positive : 1 ≤ n) (wire : Transcript) (mask : Message) (saved : ℕ → Finset Message)
    (bad : InteractiveHashing.decodeBits ((A K f).inputPred n+1) mask = none) :
    masked K f n normal i positive wire mask saved = ∅ := by simp [masked,bad]

private def WireLaw {H : Primitives} {input a b s r : ℕ} (layout : Shape) (T : TreeCode H input a b s r) : Prop :=
  ∀ first, layout.validFirst first = true → T.firstWire first =
    (NativeHonestTree.FirstTree.records first).flatMap (fun r => expand r.transcript)

private theorem WireLaw.clock {H : Primitives} {input a b a' b' s r : ℕ} (layout : Shape)
    (ha : a = a') (hb : b = b') (T : TreeCode H input a b s r) (ok : WireLaw layout T) :
    WireLaw layout (ha ▸ hb ▸ T : TreeCode H input a' b' s r) := by
  cases ha
  cases hb
  exact ok

private theorem normalWire {n d pred : ℕ} (f : Bits n → Bits d) (normal : ThresholdParameters.output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool)
    (θ : ThresholdParameters.Grid n (pred+1)) :
    WireLaw (ThresholdParameters.tree d θ normal (Nat.zero_lt_succ _)) (ProtocolGrid.normalCode f normal target mask θ) := by
  let layout := ThresholdParameters.tree d θ normal (Nat.zero_lt_succ _)
  have raw : WireLaw layout (ThresholdParameters.code f θ normal target mask) := by
    unfold ThresholdParameters.code NativeTreeProtocol.checkedCode Program.checkedTreeCode
    intro first ok
    change guardedWire _ (layout.validFirst first) _ = _
    rw [guardedWire,ite_eq_left ok]
    rfl
  unfold ProtocolGrid.normalCode
  apply WireLaw.clock
  exact raw

private abbrev code := SecondReadout.Row.code (A := A K f) (n := n) (i := i)

private theorem schedulerWire : WireLaw (shape K f n normal i) (code K f n i) := by
  let h := (ProtocolGrid.normal_iff K f n).mp normal
  exact ProtocolGrid.threshold_induction K f n h ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2
    (fun θ _ _ _ _ _ _ T => WireLaw (ThresholdParameters.tree (d n) θ h (Nat.zero_lt_succ _)) T)
    (normalWire (f n) h (K.target n) ToeplitzMask.bitHash)

include normal i in
/-- Normal native copies use exact triangular IH wire lookup. -/
theorem lookup_native : ((A K f).primitives n).ihLabel = NativeTreeProtocol.lookup := by
  let h := (ProtocolGrid.normal_iff K f n).mp normal
  exact ProtocolGrid.threshold_induction K f n h ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2
    (fun _ H _ _ _ _ _ _ => H.ihLabel = NativeTreeProtocol.lookup) (fun _ => rfl)

private theorem shape_ids : (shape K f n normal i).ids.Nodup := by
  unfold shape SourceCompletion.shape ExchangeGrammar.shapeAt ThresholdParameters.tree
  exact Shape.thresholdTree_ids_nodup _ _ _ _

section Checked

variable {R : PublicStop.Rule} {test : OpeningTest} (D : SecondReadout.Row (A K f) R n i test)
  {b : Bool} {w : Message} (O : D.Checked b w)

private abbrev wire := CopySetup.firstPart (r₁ := (A K f).firstRounds n) D.wire

private theorem checked_wire : wire K f n i D =
    (NativeHonestTree.FirstTree.records (FirstTree.ofTree O.tree)).flatMap (fun r => expand r.transcript) := by
  obtain ⟨first,record,projection⟩ := O.first D
  obtain ⟨header,parsed,second,saved,valid,index,mask,hash⟩ := ((A K f).setup n).recordedFirst_fields (code K f n i) record
  have shapeOK := (TrialWitness.checked_shape D O).1
  have sent := schedulerWire K f n D.normal i (FirstTree.ofTree O.tree) shapeOK
  rw [projection] at saved
  exact saved.symm.trans sent

/-- An actual first-opening source record reads back at its native ID from
the source-only protected prefix, including the local width checks. -/
theorem observed_leaf_wire {id : ℕ} {r : NodeRecord} {y : Message}
    (leaf : ObservedLeaf (shape K f n D.normal i) (FirstTree.ofTree O.tree) id r y) :
    ∃ N, (id,N) ∈ firstSources (shape K f n D.normal i) ∧ N.validRecord r = true ∧
      nodeWire (shape K f n D.normal i) ((wire K f n i D).take (clock (firstSources (shape K f n D.normal i)))) id =
        some r.transcript := by
  obtain ⟨N,observed⟩ := source_tag leaf
  have alignment := (tagged_aligned (shape K f n D.normal i) _ (TrialWitness.checked_shape D O).1).1
  have job : (id,N) ∈ firstSources (shape K f n D.normal i) := by
    rw [← alignment.1]
    exact List.mem_map.mpr ⟨_,observed,rfl⟩
  refine ⟨N,job,alignment.2.2 _ observed,?_⟩
  rw [nodeWire_source_prefix _ _ _ (List.mem_map.mpr ⟨_,job,rfl⟩),checked_wire K f n i D O]
  exact exact_wires _ _ (TrialWitness.checked_shape D O).1 (shape_ids K f n D.normal i)
    (List.mem_append_left _ observed)

/-- A checked reflected witness satisfying the actual saved-source formula
belongs to both native sets, before and after applying the recorded mask. -/
theorem checked_mem (positive : 1 ≤ n) (saved : ℕ → Finset Message)
    (covered : formula K f n D.normal i (fun id r _ => r.index ∈ saved id) (FirstTree.ofTree O.tree)) :
    castWord (ProtocolGrid.inputWidth K f n positive) O.firstIndex ∈
      unmasked K f n D.normal i positive (wire K f n i D) saved ∧
    castWord (ProtocolGrid.inputWidth K f n positive) O.σ ∈
      masked K f n D.normal i positive (wire K f n i D) (List.ofFn D.head.mask) saved := by
  let T := code K f n i
  let S := (A K f).setup n
  let first := FirstTree.ofTree O.tree
  have exactShape := (TrialWitness.checked_shape D O).1
  have checked := S.decoded_branch2 T O.decoded
  have verified := NativeTreeOpening.verified_first checked.2.2.2.2.2.2
  have here := candidate_mem _ (lookup_native K f n D.normal i)
    (nodeWire (shape K f n D.normal i) (wire K f n i D)) (allowed K f n D.normal i) saved
    (shape K f n D.normal i) [] first exactShape verified (fun z hz => by
      rw [checked_wire K f n i D O]
      exact exact_wires _ _ exactShape (shape_ids K f n D.normal i) hz) covered
  have firstIndex : first.index = List.ofFn O.firstIndex := (FirstTree.ofTree_index _).trans checked.2.2.1
  have indexIn : O.firstIndex ∈ rootIndices K f n D.normal i (wire K f n i D) saved :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstIndex ▸ here⟩
  refine ⟨Finset.mem_image.mpr ⟨_,indexIn,rfl⟩,?_⟩
  obtain ⟨f',record,projection⟩ := checked.1
  obtain ⟨header,parsed,_,_,_,index,mask,_⟩ := S.recordedFirst_fields T record
  have headerEq : header = D.head := Option.some.inj (parsed.symm.trans D.header)
  have rootEq : T.firstRoot f' = O.firstIndex := List.ofFn_injective (index.symm.trans (projection ▸ firstIndex))
  rw [rootEq,headerEq] at mask
  have recovered : maskString O.firstIndex D.head.mask = O.σ := by
    rw [← mask]
    funext j
    change xor (O.firstIndex j) (xor (O.firstIndex j) (O.σ j)) = O.σ j
    cases O.firstIndex j <;> cases O.σ j <;> rfl
  simp only [masked,decodeBits_ofFn]
  exact Finset.mem_image.mpr ⟨_,indexIn,congrArg (castWord (ProtocolGrid.inputWidth K f n positive)) recovered⟩

end Checked

end Grid

end
end OwfCommit.TreeCandidates
