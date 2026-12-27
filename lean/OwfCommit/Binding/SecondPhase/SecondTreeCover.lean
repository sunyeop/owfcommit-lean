import OwfCommit.Binding.SecondPhase.SecondThresholdEvent
import OwfCommit.Binding.SecondPhase.SecondSourceCount
import OwfCommit.Binding.SecondPhase.SecondTupleCount
import OwfCommit.Binding.WireSerialization
import OwfCommit.Extraction.SecondPhaseRawCut

/-! Deterministic phase-two candidate lists from the fixed first reveal and
the actual second-phase wire. -/
namespace OwfCommit.SecondTreeCover

open InteractiveHashing NativeTape.Reader NativeHonestTree NativeTreeProtocol
open NativeSenderOpening HonestOpening TwoPhaseCommitment SecondThresholdEvent
open TreeCandidates SecondReadout PublicHashKey
open scoped Classical

open private OwfCommit.TreeCandidates.Aligned OwfCommit.TreeCandidates.Aligned.append
  OwfCommit.TreeCandidates.Aligned.flatten OwfCommit.TreeCandidates.slices
  OwfCommit.TreeCandidates.slices_aligned OwfCommit.TreeCandidates.find_id
  OwfCommit.TreeCandidates.serialized from OwfCommit.Recording.Coverage.TreeCandidates
open private OwfCommit.NativeHonestTree.flatten_perm_ofFn
  OwfCommit.NativeHonestTree.flatten_map_ofFn from OwfCommit.Trees.TreeScheduleParameters
open private OwfCommit.WireSerialization.encode_of_decode from OwfCommit.Binding.WireSerialization
open private OwfCommit.TwoPhaseCommitment.CopySetup.decoded_header from OwfCommit.Commitment.TwoPhaseCommitment

noncomputable section

/-- The second-phase job at the root of a public subtree. -/
def secondSpec : Shape → NodeSpec
  | .source _ _ q | .parent _ _ q _ _ => q

/-- Complete the native local wire at a job in the second public postorder. -/
def nodeWire (layout : Shape) (wire : Transcript) (id : ℕ) : Option Transcript :=
  ((OwfCommit.TreeCandidates.slices (secondOrder layout) wire).find? (fun p => p.1 == id)).bind Prod.snd

/-- Select the first `v+1` bad positions in the fixed first opening. -/
def keepChildren (outside : List ℕ → ℕ) (light : Message → Prop)
    {m : ℕ} (children : Fin m → Shape) (path : List ℕ) (opened : Fin m → FirstTree) : Finset (Fin m) :=
  SecondPhaseRawCut.firstBad (Finset.univ.filter fun j =>
    badAt outside light (children j) (path ++ [j.val]) (opened j)) (outside path)

theorem keepChildren_card (outside : List ℕ → ℕ) (light : Message → Prop)
    (id : ℕ) (p q : NodeSpec) {m : ℕ} (children : Fin m → Shape) (path : List ℕ)
    (record : NodeRecord) (opened : Fin m → FirstTree)
    (bad : badAt outside light (.parent id p q m children) path (.parent record m opened)) :
    (keepChildren outside light children path opened).card = outside path+1 := by
  apply SecondPhaseRawCut.firstBad_card
  exact Nat.succ_le_of_lt (by simpa only [badAt,Fin.cast_eq_self,dite_true] using bad)

/-- Read the compatible outputs for these fixed tuples on a completed
second-phase IH transcript. -/
def completedWords {m : ℕ} (width : Fin m → ℕ) (N : NodeSpec) (keep : Finset (Fin m))
    (lists : Fin m → Finset Message) (τ : PublicTranscript N.challenges N.outputWidth) : Finset Message :=
  (Finset.univ.filter fun z : Bits N.outputWidth =>
    InteractiveHashing.lookup τ z ∈ NodeLabels.labels N
      (SecondTupleCount.fixedTuples width keep lists) (ParentLabels.serialize width)).image List.ofFn

/-- Starting from the fixed first opening, look up light-source fibers and
restrict each parent to its predetermined bad children. -/
def candidates (wire : ℕ → Option Transcript) (outside : List ℕ → ℕ) (light : Message → Prop)
    (leaf : Message → Transcript → Finset Message) : Shape → List ℕ → FirstTree → Finset Message
  | .source id _ _, _, .leaf _ y => (wire id).elim ∅ (leaf y)
  | .parent id _ q m children, path, .parent _ k opened =>
      if h : m = k then
        let sub := fun j => opened (Fin.cast h j)
        match (wire id).bind (decodeFrom q.challenges q.outputWidth 0) with
        | none => ∅
        | some τ => completedWords (fun j => (secondSpec (children j)).outputWidth) q
            (keepChildren outside light children path sub)
            (fun j => candidates wire outside light leaf (children j) (path ++ [j.val]) (sub j)) τ
      else ∅
  | _, _, _ => ∅

private def tagged : Shape → HonestOpening.Tree → List ((ℕ × NodeSpec) × NodeRecord)
  | .source id _ q, .leaf _ r _ _ => [((id,q),r)]
  | .parent id _ q m children, .parent _ r k opened =>
    if h : m = k then (List.ofFn fun j => tagged (children j) (opened (Fin.cast h j))).flatten ++ [((id,q),r)]
    else []
  | _, _ => []

private theorem tagged_aligned (layout : Shape) (t : HonestOpening.Tree) (ok : layout.validSecond t = true) :
    OwfCommit.TreeCandidates.Aligned (tagged layout t) (secondOrder layout) (secondRecords t) := by
  induction layout generalizing t with
  | source id p q =>
    cases t with
    | parent => cases ok
    | leaf first r y x =>
      have accepted := (Bool.and_eq_true_iff.mp ok).1
      simp [OwfCommit.TreeCandidates.Aligned,tagged,secondOrder,secondRecords,accepted]
  | parent id p q m children ih =>
    cases t with
    | leaf => cases ok
    | parent first r k opened =>
      have eq : m = k := by by_contra mismatch; simp [Shape.validSecond,mismatch] at ok
      subst k
      simp [Shape.validSecond] at ok
      have block := OwfCommit.TreeCandidates.Aligned.flatten _ _ _ (fun j => ih j (opened j) (ok.2 j))
      have root : OwfCommit.TreeCandidates.Aligned [((id,q),r)] [(id,q)] [r] := by
        simp [OwfCommit.TreeCandidates.Aligned,ok.1.1]
      simpa [tagged,secondOrder,secondRecords] using OwfCommit.TreeCandidates.Aligned.append block root

private theorem order_ids (layout : Shape) : ((secondOrder layout).map Prod.fst).Perm layout.ids := by
  induction layout with
  | source => exact .refl _
  | parent id p q m children ih =>
    simp only [secondOrder,Shape.ids,List.map_append,List.map_singleton,OwfCommit.NativeHonestTree.flatten_map_ofFn]
    exact ((OwfCommit.NativeHonestTree.flatten_perm_ofFn _ _ ih).append_right [id]).trans List.perm_append_comm

private theorem exact_wires (layout : Shape) (t : HonestOpening.Tree)
    (ok : layout.validSecond t = true) (ids : layout.ids.Nodup)
    {z : (ℕ × NodeSpec) × NodeRecord} (seen : z ∈ tagged layout t) :
    nodeWire layout ((secondRecords t).flatMap fun r => expand r.transcript) z.1.1 = some z.2.transcript := by
  let rows := tagged layout t
  have aligned := tagged_aligned layout t ok
  have wire : rows.flatMap (fun z => expand z.2.transcript) =
      (secondRecords t).flatMap (fun r => expand r.transcript) := by
    rw [← aligned.2.1,List.flatMap_map]
  unfold nodeWire
  rw [← aligned.1,← wire,OwfCommit.TreeCandidates.slices_aligned rows aligned.2.2]
  let values := rows.map (fun z => (z.1.1,some z.2.transcript))
  have unique : (values.map Prod.fst).Nodup := by
    have uniqueJobs : ((rows.map Prod.fst).map Prod.fst).Nodup := by
      rw [aligned.1]
      exact (order_ids layout).nodup_iff.mpr ids
    simpa only [values,List.map_map,Function.comp_def] using uniqueJobs
  have hit : (z.1.1,some z.2.transcript) ∈ values := List.mem_map.mpr ⟨z,seen,rfl⟩
  rw [OwfCommit.TreeCandidates.find_id values unique hit]
  rfl

/-- All leaves of the native shape use the same scheduled second source spec. -/
def sourceSpecs (N : NodeSpec) : Shape → Prop
  | .source _ _ q => q = N
  | .parent _ _ _ _ children => ∀ j, sourceSpecs N (children j)

private theorem index_length (layout : Shape) (t : HonestOpening.Tree) (ok : layout.validSecond t = true) :
    t.secondIndex.length = (secondSpec layout).outputWidth := by
  cases layout with
  | source id p q =>
    cases t with
    | parent => cases ok
    | leaf first r y x => exact (q.checked_record_fields r (Bool.and_eq_true_iff.mp ok).1).2.1
  | parent id p q m children =>
    cases t with
    | leaf => cases ok
    | parent first r k opened =>
      have eq : m = k := by by_contra mismatch; simp [Shape.validSecond,mismatch] at ok
      subst k
      simp [Shape.validSecond] at ok
      exact (q.checked_record_fields r ok.1.1).2.1

private theorem cover (H : Primitives) (realHash : NodePrimitives H) (lookupWire : H.ihLabel = NativeTreeProtocol.lookup)
    (wire : ℕ → Option Transcript) (outside : List ℕ → ℕ) (light : Message → Prop)
    (leaf : Message → Transcript → Finset Message) (source : NodeSpec)
    (leaf_mem : ∀ (p q : NodeRecord) (y x : Message), light y →
      source.validRecord q = true → (HonestOpening.Tree.leaf p q y x).verify H = true →
      q.index ∈ leaf y q.transcript)
    (layout : Shape) (path : List ℕ) (t : HonestOpening.Tree)
    (shape : sourceSpecs source layout) (ok : layout.validSecond t = true) (verified : t.verify H = true)
    (aligned : ∀ z ∈ tagged layout t, wire z.1.1 = some z.2.transcript)
    (bad : badAt outside light layout path (FirstTree.ofTree t)) :
    t.secondIndex ∈ candidates wire outside light leaf layout path (FirstTree.ofTree t) := by
  induction layout generalizing path t with
  | source id p q =>
    cases t with
    | parent => cases ok
    | leaf first r y x =>
      have fit : q = source := shape
      have atWire : wire id = some r.transcript := aligned ((id,q),r) (by simp [tagged])
      simp only [candidates,FirstTree.ofTree,atWire,Option.elim_some,HonestOpening.Tree.secondIndex]
      exact leaf_mem first r y x bad (fit ▸ (Bool.and_eq_true_iff.mp ok).1) verified
  | parent id p q m children ih =>
    cases t with
    | leaf => cases ok
    | parent first r k sub =>
      have eq : m = k := by by_contra mismatch; simp [Shape.validSecond,mismatch] at ok
      subst k
      simp [Shape.validSecond] at ok
      let before := fun j => FirstTree.ofTree (sub j)
      let width := fun j => (secondSpec (children j)).outputWidth
      let keep := keepChildren outside light children path before
      let lists := fun j => candidates wire outside light leaf (children j) (path ++ [j.val]) (before j)
      let raw := childInput HonestOpening.Tree.secondIndex sub
      have atWire : wire id = some r.transcript := aligned ((id,q),r) (by simp [tagged])
      obtain ⟨_,_,_,τ,decoded⟩ := q.checked_record_fields r ok.1.1
      have checked : labelMatches H r raw = true := by
        rw [labelMatches,beq_iff_eq]
        exact (NativeTreeOpening.verified_second_parent verified).1
      obtain ⟨index,seed,indexEq,_,label⟩ := record_label H lookupWire q r raw ok.1.1 checked
      let tuple (j : Fin m) := (OwfCommit.TreeCandidates.serialized
        (index_length (children j) (sub j) (ok.2 j))).choose
      have words (j : Fin m) : List.ofFn (tuple j) = (sub j).secondIndex :=
        (OwfCommit.TreeCandidates.serialized (index_length (children j) (sub j) (ok.2 j))).choose_spec
      have flat : ParentLabels.serialize width tuple = raw :=
        congrArg List.flatten (congrArg List.ofFn (funext words))
      have allowedTuple : tuple ∈ SecondTupleCount.fixedTuples width keep lists := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,fun j selected => ?_⟩
        have jbad : badAt outside light (children j) (path ++ [j.val]) (before j) :=
          (Finset.mem_filter.mp (SecondPhaseRawCut.firstBad_subset _ selected)).2
        rw [words]
        apply ih j _ _ (shape j) (ok.2 j) ((NativeTreeOpening.verified_second_parent verified).2 j)
        · intro z seen
          apply aligned
          simp only [tagged,Fin.cast_eq_self]
          exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,seen⟩)
        · exact jbad
      have found : r.index ∈ completedWords width q keep lists τ := by
        apply Finset.mem_image.mpr
        refine ⟨index,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,indexEq⟩
        refine (NodeLabels.lookup_mem_iff _ _ _ H realHash τ index).mpr ⟨tuple,allowedTuple,?_,seed,?_⟩
        · rw [flat]
          exact ok.1.2
        · rw [flat,OwfCommit.WireSerialization.encode_of_decode decoded]
          exact label
      simpa only [candidates,FirstTree.ofTree,Fin.cast_eq_self,dite_true,atWire,Option.bind_some,decoded,
        HonestOpening.Tree.secondIndex] using found

private def WireLaw {H : Primitives} {input a b s r : ℕ} (layout : Shape) (T : TreeCode H input a b s r) : Prop :=
  ∀ t, layout.validSecond t = true → T.secondWire t = (secondRecords t).flatMap (fun r => expand r.transcript)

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
    intro t ok
    change guardedWire _ (layout.validSecond t) _ = _
    rw [guardedWire,ite_eq_left ok]
    rfl
  unfold ProtocolGrid.normalCode
  apply WireLaw.clock
  exact raw

private theorem regular_sources (widths : ℕ → NodeSpec × NodeSpec) (level id : ℕ) :
    sourceSpecs (widths 0).2 (Shape.regular widths level id) := by
  induction level generalizing id with
  | zero => rfl
  | succ level ih => exact fun j => ih (id+1+j.val*subtreeSize level)

section Native

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n))
private abbrev A := ProtocolGrid.schedule K f
private abbrev layout := SourceCompletion.shape K f n normal i
private abbrev fit := (ProtocolGrid.normal_iff K f n).mp normal
private abbrev code := Row.code (A := A K f) (n := n) (i := i)
private abbrev bucket := SecondSourceCount.bucket K f n normal i

private theorem schedulerWire : WireLaw (layout K f n normal i) (code K f n i) := by
  let h := fit K f n normal
  exact ProtocolGrid.threshold_induction K f n h ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2
    (fun θ _ _ _ _ _ _ T => WireLaw (ThresholdParameters.tree (d n) θ h (Nat.zero_lt_succ _)) T)
    (normalWire (f n) h (K.target n) ToeplitzMask.bitHash)

private theorem native_sources :
    sourceSpecs (SecondSourceCount.spec (d := d n) (bucket K f n normal i) (fit K f n normal))
      (layout K f n normal i) := by
  let θ := ProtocolGrid.thresholdAt K f n (fit K f n normal) ((A K f).copies.pair n i).1
  let widths := ThresholdParameters.widths (d n) θ (fit K f n normal)
  change sourceSpecs (widths 0).2 (ThresholdParameters.tree (d n) θ (fit K f n normal) (Nat.zero_lt_succ _))
  exact fun j => regular_sources widths (ThresholdParameters.depth n) (1+j.val*subtreeSize (ThresholdParameters.depth n))

/-- Read the fixed source image in its native width, then keep all labels
witnessed by its whole preimage fiber on the local second-phase wire. -/
def leafWords (y : Message) (raw : Transcript) : Finset Message :=
  match decodeBits (d n) (y.take (d n)) with
  | none => ∅
  | some value =>
    if ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value = y then
      SecondSourceCount.words (f n) (bucket K f n normal i) (fit K f n normal) value (expand raw)
    else ∅

private theorem leafWords_pad (value : Bits (d n)) (raw : Transcript) :
    leafWords K f n normal i (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value) raw =
    SecondSourceCount.words (f n) (bucket K f n normal i) (fit K f n normal) value (expand raw) := by
  have take_pad :
      (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value).take (d n) = List.ofFn value := by
    simpa only [ThresholdParameters.pad,List.length_ofFn] using (List.take_left (l₁ := List.ofFn value))
  simp [leafWords,take_pad]

end Native

section Copy

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (normal : (A I.wire f).normal n = true)
  (i : Fin ((A I.wire f).copies.count n)) (slack : ℕ)

/-- The candidate set for the specified fixed first opening and the
observed public second wire of this copy. -/
def rootWords (first : FirstTree) (wire : Transcript) : Finset Message :=
  candidates (nodeWire (layout I.wire f n normal i) wire) (allowed I.wire f n normal i)
    (light I f n i normal slack) (leafWords I.wire f n normal i) (layout I.wire f n normal i) [] first

/-- Every checked second output with this fixed bad first reveal is in the
same recursive candidate set, regardless of the second opening witness. -/
theorem checked_mem {R : PublicStop.Rule} {test : OpeningTest} (D : Row (A I.wire f) R n i test)
    {b : Bool} {w : Message} (O : D.Checked b w) {first : FirstTree}
    (fixed : FirstTree.ofTree O.tree = first) (bad : badRoot I f n i normal slack first) :
    O.tree.secondIndex ∈ rootWords I f n normal i slack first
      (CopySetup.secondPart (r₁ := (A I.wire f).firstRounds n) (r₂ := (A I.wire f).secondRounds n) D.wire) := by
  subst first
  have ok : (layout I.wire f n normal i).validSecond O.tree = true := (TrialWitness.checked_shape D O).2
  have opened := ((A I.wire f).setup n).decoded_branch2 _ O.decoded
  have verified := opened.2.2.2.2.2.2
  have wire := opened.2.1.symm.trans (schedulerWire I.wire f n normal i O.tree ok)
  have ids : (layout I.wire f n normal i).ids.Nodup := by
    unfold layout SourceCompletion.shape ExchangeGrammar.shapeAt ThresholdParameters.tree
    exact Shape.thresholdTree_ids_nodup _ _ _ _
  have realHash : NodePrimitives ((A I.wire f).primitives n) := by
    let h := fit I.wire f n normal
    exact ProtocolGrid.threshold_induction I.wire f n h ((A I.wire f).copies.pair n i).1 ((A I.wire f).copies.pair n i).2
      (fun _ H _ _ _ _ _ _ => NodePrimitives H) (fun _ => NativeTreeProtocol.nodePrimitives _ _ _)
  unfold rootWords
  rw [wire]
  refine cover _ realHash (lookup_native I.wire f n normal i) _ _ _ _ _
    (fun p q y x lite valid proof => ?_) _ _ _ (native_sources I.wire f n normal i) ok verified
    (fun z occurs => exact_wires _ _ ok ids occurs) bad
  obtain ⟨value,padded,_⟩ := lite
  subst y
  rw [leafWords_pad]
  exact SecondSourceCount.checked_grid_mem I.wire f n normal i value p q x valid proof

/-- The two checked outputs use the opening decoded from this public copy,
including the exact stored first proof. -/
theorem badPair_recorded_two {C : Circuit} {R : PublicStop.Rule} {q : SampledWitness.Report C (F.width n)}
    (pair : BadPair I f R n i normal slack q) :
    let t := (A I.wire f).copies.readCopy n q.transcript i
    let T := Row.code (A := A I.wire f) (n := n) (i := i)
    ∃ σ first, ((A I.wire f).setup n).recordedFirst T t = some (σ,first) ∧
      t.length = (A I.wire f).copies.span n ∧
      badRoot I f n i normal slack (T.firstProof first) ∧
      2 ≤ (rootWords I f n normal i slack (T.firstProof first)
        (CopySetup.secondPart (r₁ := (A I.wire f).firstRounds n) (r₂ := (A I.wire f).secondRounds n) t)).card := by
  obtain ⟨p,history,_,D,_,w,v,O,B,_,bad,same,_,distinct⟩ := pair
  have wire : D.wire = (A I.wire f).copies.readCopy n q.transcript i :=
    congrArg (fun t => (A I.wire f).copies.readCopy n t i) ((D.transcript_eq q.basis).symm.trans history)
  obtain ⟨first,opened,proof⟩ := O.first D
  have length : D.wire.length = (A I.wire f).copies.span n := by
    obtain ⟨_,_,_,_,_,size,_,_,_⟩ :=
      OwfCommit.TwoPhaseCommitment.CopySetup.decoded_header ((A I.wire f).setup n) (Row.code (i := i))
        O.decoded
    exact size
  let S := rootWords I f n normal i slack (FirstTree.ofTree O.tree)
    (CopySetup.secondPart (r₁ := (A I.wire f).firstRounds n) (r₂ := (A I.wire f).secondRounds n) D.wire)
  have one : O.tree.secondIndex ∈ S := checked_mem I f n normal i slack D O rfl bad
  have two : B.tree.secondIndex ∈ S := checked_mem I f n normal i slack D B same.symm bad
  refine ⟨O.σ,first,wire ▸ opened,wire ▸ length,by rwa [proof],?_⟩
  rw [proof,← wire]
  change 2 ≤ S.card
  have incl : ({O.tree.secondIndex,B.tree.secondIndex} : Finset Message) ⊆ S := by
    intro x h
    rcases Finset.mem_insert.mp h with rfl | other
    · exact one
    · exact (Finset.mem_singleton.mp other).symm ▸ two
  simpa [Finset.card_pair distinct] using Finset.card_le_card incl

theorem badPair_two {C : Circuit} {R : PublicStop.Rule} {q : SampledWitness.Report C (F.width n)}
    (pair : BadPair I f R n i normal slack q) :
    ∃ first, badRoot I f n i normal slack first ∧
      2 ≤ (rootWords I f n normal i slack first
        (CopySetup.secondPart (r₁ := (A I.wire f).firstRounds n) (r₂ := (A I.wire f).secondRounds n)
          ((A I.wire f).copies.readCopy n q.transcript i))).card := by
  obtain ⟨_,first,_,_,bad,two⟩ := badPair_recorded_two I f n normal i slack pair
  exact ⟨(Row.code (A := A I.wire f) (n := n) (i := i)).firstProof first,bad,two⟩

end Copy

end
end OwfCommit.SecondTreeCover
