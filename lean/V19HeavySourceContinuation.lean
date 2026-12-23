import V19ProtectedMiss
import V19PhysicalFingerprint
import V19SecondTerminalMass
import V19SourceGuessEffect

/-! Read the source tag from the actual measured reflected report. The seed
is sampled after the report and uses the recorder's fingerprint function. -/
namespace OwfCommit.V19HeavySourceContinuation

open InteractiveHashing NativeSenderOpening TwoPhaseCommitment HonestOpening
open NativeTape.Reader NativeHonestTree
open V19PublicKey V19KeyInjection V19TreeCandidates V19TrialWitness V19SampledWitness
open SourceStopExecution.Recorder
open scoped Classical

open private OwfCommit.V19TreeCandidates.serialized OwfCommit.V19TreeCandidates.find_id from V19TreeCandidates

noncomputable section

/-- The first IH record and its reflected preimage at a chronological source. -/
structure SourceReading where
  job : ℕ × NodeSpec
  first : NodeRecord
  image : Message
  preimage : Message

/-- Traverse source slots in exactly the native sources-first order. -/
def readings : Shape → HonestOpening.Tree → List SourceReading
  | .source id P _, .leaf first _ y x => [⟨(id,P),first,y,x⟩]
  | .parent _ _ _ m child, .parent _ _ k opened =>
    if fit : m = k then (List.ofFn fun a => readings (child a) (opened (Fin.cast fit a))).flatten
    else []
  | _, _ => []

theorem readings_jobs (layout : Shape) (tree : HonestOpening.Tree)
    (valid : layout.validFirst (FirstTree.ofTree tree) = true) :
    (readings layout tree).map SourceReading.job = firstSources layout := by
  induction layout generalizing tree with
  | source id P Q =>
    cases tree with
    | leaf => rfl
    | parent => cases valid
  | parent id P Q m child ih =>
    cases tree with
    | leaf => cases valid
    | parent first second k opened =>
      have fit : m = k := by by_contra h; simp [FirstTree.ofTree,Shape.validFirst,h] at valid
      subst k
      simp [FirstTree.ofTree,Shape.validFirst] at valid
      simp [readings,firstSources,List.map_flatten,List.map_ofFn,Function.comp_def,
        fun a => ih a (opened a) (valid.2 a)]

private theorem reading_leaf (layout : Shape) (tree : HonestOpening.Tree)
    (valid : layout.validFirst (FirstTree.ofTree tree) = true)
    {x : SourceReading} (member : x ∈ readings layout tree) :
    x.job.2.validRecord x.first = true ∧
    ObservedLeaf layout (FirstTree.ofTree tree) x.job.1 x.first x.image ∧
    ∃ path, SourceLeaf tree path x.image x.preimage := by
  induction layout generalizing tree with
  | source id P Q =>
    cases tree with
    | leaf first second y value =>
      simp only [readings,List.mem_singleton] at member
      subst x
      exact ⟨(Bool.and_eq_true_iff.mp valid).1,.here id P Q first y,[],.here first second y value⟩
    | parent => cases valid
  | parent id P Q m child ih =>
    cases tree with
    | leaf => cases valid
    | parent first second k opened =>
      have fit : m = k := by by_contra h; simp [FirstTree.ofTree,Shape.validFirst,h] at valid
      subst k
      simp [FirstTree.ofTree,Shape.validFirst] at valid
      simp only [readings,Fin.cast_eq_self,dite_true] at member
      obtain ⟨l,inside,here⟩ := List.mem_flatten.mp member
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp inside
      obtain ⟨checked,source,path,leaf⟩ := ih a (opened a) (valid.2 a) here
      exact ⟨checked,.child id P Q child first (fun a => FirstTree.ofTree (opened a)) a source,
        a.val :: path,.child first second opened a leaf⟩

private theorem observed_reading {layout : Shape} {first : FirstTree} {id : ℕ}
    {r : NodeRecord} {y : Message} (seen : ObservedLeaf layout first id r y)
    (tree : HonestOpening.Tree) (projected : FirstTree.ofTree tree = first) :
    ∃ x ∈ readings layout tree, x.job.1 = id ∧ x.first = r ∧ x.image = y := by
  induction seen generalizing tree with
  | here id P Q record value =>
    cases tree with
    | leaf p q image x =>
      have h := FirstTree.leaf.inj projected
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨(id,P),p,image,x⟩,by simp [readings],rfl,rfl,rfl⟩
    | parent => cases projected
  | child id P Q children record opened a leaf ih =>
    cases tree with
    | leaf => cases projected
    | parent p q k subs =>
      change FirstTree.parent p k (fun j => FirstTree.ofTree (subs j)) = _ at projected
      cases projected
      obtain ⟨x,here,key,firstEq,img⟩ := ih (subs a) rfl
      refine ⟨x,?_,key,firstEq,img⟩
      simp only [readings,Fin.cast_eq_self,dite_true]
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨a,rfl⟩,here⟩

private theorem observed_unique {layout : Shape} {tree : HonestOpening.Tree}
    (shaped : layout.validFirst (FirstTree.ofTree tree) = true)
    (distinct : ((firstSources layout).map Prod.fst).Nodup) {id : ℕ}
    {r₁ r₂ : NodeRecord} {y₁ y₂ : Message}
    (one : ObservedLeaf layout (FirstTree.ofTree tree) id r₁ y₁)
    (two : ObservedLeaf layout (FirstTree.ofTree tree) id r₂ y₂) : r₁ = r₂ ∧ y₁ = y₂ := by
  obtain ⟨a,ha,ka,ra,ya⟩ := observed_reading one tree rfl
  obtain ⟨b,hb,kb,rb,yb⟩ := observed_reading two tree rfl
  let keyed := (readings layout tree).map (fun x => (x.job.1,x))
  have keys : (keyed.map Prod.fst).Nodup := by
    rw [← readings_jobs layout tree shaped,List.map_map] at distinct
    simpa only [keyed,List.map_map,Function.comp_def] using distinct
  have atA : (id,a) ∈ keyed := List.mem_map.mpr ⟨a,ha,by simp [ka]⟩
  have atB : (id,b) ∈ keyed := List.mem_map.mpr ⟨b,hb,by simp [kb]⟩
  have readA : (keyed.find? fun p => p.1 == id) = some (id,a) :=
    OwfCommit.V19TreeCandidates.find_id keyed keys atA
  have readB : (keyed.find? fun p => p.1 == id) = some (id,b) :=
    OwfCommit.V19TreeCandidates.find_id keyed keys atB
  have eq : a = b := congrArg Prod.snd (Option.some.inj (readA.symm.trans readB))
  subst b
  exact ⟨ra.symm.trans rb,ya.symm.trans yb⟩

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f

variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
private abbrev layout := V19SourceClock.shape I.wire f n normal i
private abbrev code := V19SecondReadout.Row.code (A := A I f) (n := n) (i := i)
private abbrev width := V19Parameters.output n 0

/-- Decode the reflected basis label against the report's own public wire. -/
def reflectedTree (q : Report C (F.width n)) : Option HonestOpening.Tree :=
  ((A I f).copies.copyWitness n (C.witness q.transcript q.control q.basis) i).bind fun word =>
    ((((A I f).setup n).copyCode (code I f n i)).decode
      ((A I f).copies.readCopy n q.transcript i) word).bind fun
    | .branch2 _ _ _ _ _ _ _ _ tree => some tree
    | .branch1 .. => none

/-- The tag contains the scheduled source ID, the actual first IH index,
and the checked preimage. The reported fingerprint is computed from f(x). -/
structure Tag (n : ℕ) where
  id : ℕ
  index : Fin (2^V19Parameters.output n 0)
  preimage : Bits n

/-- A malformed, aborted or dummy slot produces no successful tag. -/
def tagAt (site : ℕ) (q : Report C (F.width n)) : Option (Tag n) :=
  (reflectedTree I f n i q).bind fun tree =>
    (readings (layout I f n i normal) tree)[site]?.bind fun src =>
      (decodeBits (width n) src.first.index).bind fun z =>
        (decodeBits n (src.preimage.take n)).map fun x =>
          ⟨src.job.1,PermutationDecoder.binary (width n) z,x⟩

private theorem take_pad {k w : ℕ} (a : Bits k) :
    (V19Parameters.pad w a).take k = List.ofFn a := by
  simpa only [V19Parameters.pad,List.length_ofFn] using (List.take_left (l₁ := List.ofFn a))

variable (positive : 1 ≤ n)

/-- A report from the actual trial yields the scheduled site's exact source
tag and the source record on the public wire before the first mask. -/
private theorem tagAt_checked_details {q : Report C (F.width n)} (valid : Valid I f C R n i positive q)
    {site id : ℕ} {N : NodeSpec}
    (scheduled : (firstSources (layout I f n i normal))[site]? = some (id,N))
    {t : Transcript} {mask : Message} (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript) :
    ∃ (z : Bits (width n)) (x : Bits n) (r : NodeRecord),
      tagAt I f n i normal site q = some ⟨id,PermutationDecoder.binary (width n) z,x⟩ ∧
      r.index = List.ofFn z ∧ N.validRecord r = true ∧
      labelMatches ((A I f).primitives n) r (V19Parameters.pad (V19Parameters.inputWidth n (d n)) (f n x)) = true ∧
      nodeWire (layout I f n i normal) (V19MaskCandidates.sourceWire I.wire f n normal i t) id =
        some r.transcript ∧
      ∃ tree, reflectedTree I f n i q = some tree ∧ (layout I f n i normal).validFirst (FirstTree.ofTree tree) = true ∧
        ObservedLeaf (layout I f n i normal) (FirstTree.ofTree tree) id r
          (V19Parameters.pad (V19Parameters.inputWidth n (d n)) (f n x)) := by
  obtain ⟨p,tapeWire,_,D,_,word,_,O,_,encoded,_,_,_⟩ := valid
  have reportWire : D.transcript = q.transcript := (D.transcript_eq q.basis).symm.trans tapeWire
  have tree : reflectedTree I f n i q = some O.tree := by
    unfold reflectedTree
    rw [encoded,Option.bind_some,← reportWire]
    rw [O.decoded]
    rfl
  have shaped : (layout I f n i normal).validFirst (FirstTree.ofTree O.tree) = true :=
    (checked_shape D O).1
  have siteJob : (readings (layout I f n i normal) O.tree)[site]?.map SourceReading.job = some (id,N) := by
    rw [← List.getElem?_map,readings_jobs _ _ shaped]
    exact scheduled
  cases read : (readings (layout I f n i normal) O.tree)[site]? with
  | none => simp [read] at siteJob
  | some leaf =>
    have job : leaf.job = (id,N) := by simpa only [read,Option.map_some,Option.some.injEq] using siteJob
    obtain ⟨k,atK⟩ := List.getElem?_eq_some_iff.mp read
    have contained := List.getElem_mem k
    rw [atK] at contained
    obtain ⟨localCheck,seen,path,onPath⟩ := reading_leaf _ _ shaped contained
    obtain ⟨⟨x,rawPadded,imagePadded⟩,_⟩ := checked_source_preimage D positive O onPath
    have src := List.mem_of_getElem? scheduled
    have len : N.outputWidth = width n := V19ProtectedMiss.source_width I f n i normal src
    have nodeOK : N.validRecord leaf.first = true := by rwa [job] at localCheck
    have length : leaf.first.index.length = width n := ((N.checked_record_fields _ nodeOK).2.1).trans len
    obtain ⟨z,wordEq⟩ := OwfCommit.V19TreeCandidates.serialized length
    refine ⟨z,x,leaf.first,?_,wordEq.symm,nodeOK,?_,?_,O.tree,tree,shaped,?_⟩
    · simp only [tagAt,tree,Option.bind_some,read,← wordEq,decodeBits_ofFn,rawPadded,take_pad,Option.map_some,job]
    · exact imagePadded ▸ seen.label (NativeTreeOpening.verified_first
        (((A I f).setup n).decoded_branch2 _ O.decoded).2.2.2.2.2.2)
    · obtain ⟨key,has⟩ := extended
      rw [← reportWire] at has
      have wire := V19SourceMiss.firstWire_eq (A I f) n i clock has
      obtain ⟨N',_,_,atWire⟩ := observed_leaf_wire I.wire f n i D O seen
      change nodeWire (layout I f n i normal)
        ((CopySetup.firstPart (r₁ := (A I f).firstRounds n) D.wire).take
          (V19SourceClock.sourceRounds I.wire f n normal i)) leaf.job.1 =
        some leaf.first.transcript at atWire
      rw [wire,job] at atWire
      exact atWire
    · simpa only [job,imagePadded] using seen

/-- A valid report supplies the actual first-wire index and preimage at
the selected chronological source slot. -/
theorem tagAt_checked {q : Report C (F.width n)} (valid : Valid I f C R n i positive q)
    {site id : ℕ} {N : NodeSpec}
    (scheduled : (firstSources (layout I f n i normal))[site]? = some (id,N))
    {t : Transcript} {mask : Message} (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript) :
    ∃ (z : Bits (width n)) (x : Bits n) (r : NodeRecord),
      tagAt I f n i normal site q = some ⟨id,PermutationDecoder.binary (width n) z,x⟩ ∧
      r.index = List.ofFn z ∧ N.validRecord r = true ∧
      labelMatches ((A I f).primitives n) r (V19Parameters.pad (V19Parameters.inputWidth n (d n)) (f n x)) = true ∧
      nodeWire (layout I f n i normal) (V19MaskCandidates.sourceWire I.wire f n normal i t) id =
        some r.transcript := by
  obtain ⟨z,x,r,tag,idx,ok,label,wire,_⟩ := tagAt_checked_details I f R n i normal positive
    valid scheduled clock extended
  exact ⟨z,x,r,tag,idx,ok,label,wire⟩

private theorem reflected_of_checkedFirst {q : Report C (F.width n)} {first : FirstTree}
    (check : V19SourceMiss.checkedFirst I f R n i positive q first) :
    ∃ tree, reflectedTree I f n i q = some tree ∧ FirstTree.ofTree tree = first := by
  obtain ⟨p,history,_,D,_,w,O,reported,_,rfl⟩ := check
  refine ⟨O.tree,?_,rfl⟩
  have wire : D.transcript = q.transcript := (D.transcript_eq q.basis).symm.trans history
  rw [reflectedTree,reported,Option.bind_some,← wire,O.decoded]
  rfl

private theorem mem_table_iff {siteCount : ℕ} (slot : Fin siteCount) {id : ℕ} {N : NodeSpec}
    (scheduled : (firstSources (layout I f n i normal))[slot.val]? = some (id,N))
    (slack : ℕ) (t : Transcript) (z : Bits (width n)) (x : Bits n) (r : NodeRecord)
    (indexWord : r.index = List.ofFn z) (valid : N.validRecord r = true)
    (label : labelMatches ((A I f).primitives n) r (V19Parameters.pad (V19Parameters.inputWidth n (d n)) (f n x)) = true)
    (wire : nodeWire (layout I f n i normal) (V19MaskCandidates.sourceWire I.wire f n normal i t) id =
      some r.transcript) :
    f n x ∈ V19MaskCandidates.heavyTable (sites := siteCount) I.wire f n normal i slack t slot
      ((PermutationDecoder.binary (width n)) z) ↔
      V19SourceHeavy.heavy (f n) (V19MaskCandidates.cut I.wire f n normal i slack) (f n x) := by
  let index := PermutationDecoder.binary (width n) z
  let cut := V19MaskCandidates.cut I.wire f n normal i slack
  have widthEq : N.outputWidth = width n :=
    V19ProtectedMiss.source_width I f n i normal (List.mem_of_getElem? scheduled)
  have dec : V19LoggedCandidates.decode N.outputWidth index.val = some r.index := by
    rw [widthEq,indexWord]
    exact V19LoggedCandidates.decode_encode z
  have table : V19MaskCandidates.heavyTable (sites := siteCount) I.wire f n normal i slack t slot index =
      V19SourceHeavy.images (f n) cut N r.transcript r.index :=
    V19SourceHeavy.table_at (f n) cut scheduled wire dec
  have compatible : V19SourceHeavy.compatible (n := n) N r.transcript r.index (f n x) := by
    obtain ⟨word,seed,wordEq,_,read⟩ := record_label ((A I f).primitives n) (lookup_native I.wire f n normal i)
      N r _ valid label
    refine ⟨seed,?_⟩
    rwa [verifyWireLabel,beq_iff_eq,wordEq,V19ProtectedMiss.native_hash I f n i normal] at read
  rw [table,V19SourceHeavy.mem_images]
  exact ⟨And.left,fun h => ⟨h,compatible⟩⟩

/-- The index missed by the physical source learner is precisely the one
decoded by the continuation at that chronological source. -/
theorem heavyMiss_tagAt {sites T padded estimates seeds fingerprints : ℕ}
    (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (raw : V19RawSource.Raw T padded estimates seeds (2^width n) fingerprints)
    {q : Report C (F.width n)} (valid : Valid I f C R n i positive q)
    (slot : Fin sites) {id : ℕ} {N : NodeSpec}
    (scheduled : (firstSources (layout I f n i normal))[slot.val]? = some (id,N))
    {t : Transcript} {mask : Message} (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript)
    (miss : V19SourceMiss.heavyMiss I f R n i normal positive (V19MaskCandidates.heavyLeaf I.wire f n normal i slack)
      (V19MaskCandidates.saved (sites := sites) I.wire f n normal i slack fingerprint t raw) id (some q)) :
    ∃ z : Fin (2^width n), ∃ x : Bits n,
      tagAt I f n i normal slot.val q = some ⟨id,z,x⟩ ∧
      f n x ∈ V19MaskCandidates.heavyTable I.wire f n normal i slack t slot z ∧
      V19LoggedCandidates.first (V19MaskCandidates.heavyTable I.wire f n normal i slack t)
        fingerprint raw slot ≠ some z.val := by
  obtain ⟨w,x,r,tag,indexWord,ok,label,wire,tree,decode,shaped,observed⟩ :=
    tagAt_checked_details I f R n i normal positive valid scheduled clock extended
  obtain ⟨reported,reports,first,checked,r',y',leaf,isHeavy,absent⟩ := miss
  obtain rfl := Option.some.inj reports
  obtain ⟨other,otherDecode,firstEq⟩ := reflected_of_checkedFirst I f R n i positive checked
  have same : tree = other := Option.some.inj (decode.symm.trans otherDecode)
  subst other
  rw [← firstEq] at leaf
  obtain ⟨recordEq,imageEq⟩ := observed_unique shaped (V19ProtectedMiss.source_distinct I f n i normal) observed leaf
  rw [← recordEq] at absent
  rw [← imageEq] at isHeavy
  let z := PermutationDecoder.binary (width n) w
  have heavy : V19SourceHeavy.heavy (f n) (V19MaskCandidates.cut I.wire f n normal i slack) (f n x) := by
    obtain ⟨value,padEq,heavy⟩ := isHeavy
    have rawEq : List.ofFn value = List.ofFn (f n x) := by
      simpa only [take_pad] using congrArg (List.take (d n)) padEq
    rwa [List.ofFn_injective rawEq] at heavy
  have included := (mem_table_iff I f n i normal slot scheduled slack t w x r indexWord ok label wire).mpr heavy
  refine ⟨z,x,tag,included,?_⟩
  intro already
  have recordedIndex : V19LoggedCandidates.decode N.outputWidth z.val = some r.index := by
    rw [V19ProtectedMiss.source_width I f n i normal (List.mem_of_getElem? scheduled),indexWord]
    exact V19LoggedCandidates.decode_encode w
  exact absent (V19LoggedCandidates.leafWords_at (V19ProtectedMiss.source_distinct I f n i normal)
    scheduled _ already recordedIndex)
/-- The native recorder's Toeplitz fingerprint on the decoded source value. -/
def fingerprintRecord (b : ℕ) (tag : Tag n) (g : Fin (2^V19SourceExtraction.fingerprintBits (d n) b)) :
    Record (2^width n) (2^b) :=
  some (tag.index,V19LoggedFingerprint.fingerprint (d n) b g (f n tag.preimage))

private abbrev Seeds (b : ℕ) := Fin (2^V19SourceExtraction.fingerprintBits (d n) b)
private instance seeds_nonempty (b : ℕ) : Nonempty (Seeds (d := d) n b) := ⟨⟨0,by positivity⟩⟩

section Measured

open V19PrivateStopping ProverInstruments RecorderInstrument

variable (D : Recording C) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
  {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
  (plan : Plan Ω E (Bits (F.width n)) C.memory)
  (t : Transcript) (mask : Message) (control : C.Control) (memory : D.Memory) (state : State C.memory)
  (b : ℕ) (site : ℕ)

local notation "trial" => (V19LookaheadWitness.experiment I f D R n i normal L negate positive W
  plan t mask control memory state)

private abbrev Stop := V19SecondTerminalMass.Stop (Ω := Ω) (E := E) (F := F) (C := C) n W

/-- Keep the stopped root context and the actual reflected report, then
sample the independent fingerprint seed for the selected source. -/
def markedLookahead : PMF ((Stop (Ω := Ω) (E := E) (F := F) (C := C) n W × Option (Report C (F.width n))) ×
    Seeds (d := d) n b × Record (2^width n) (2^b)) :=
  (trial).bind fun o => (PMF.uniformOfFintype (Seeds (d := d) n b)).map fun g =>
    (o,g,o.2.bind fun q => (tagAt I f n i normal site q).bind fun tag => fingerprintRecord f n b tag g)

/-- Forgetting the added observations recovers the exact original physical
lookahead law, including failed trials and aborted copies. -/
theorem marked_erase : (markedLookahead I f R n i normal positive D L negate W plan
    t mask control memory state b site).map Prod.fst = trial := by
  simp only [markedLookahead,PMF.map_bind,PMF.map_comp,Function.comp_def]
  refine (congrArg (PMF.bind trial) ?_).trans (PMF.bind_pure _)
  funext o
  exact PMF.map_const _ _

/-- On support the tag is from the selected physical slot, and the
fingerprint is the one used by the original source-record reader. -/
theorem marked_checked {st} {q : Report C (F.width n)} {g : Seeds (d := d) n b}
    {z : Record (2^width n) (2^b)} {id : ℕ} {N : NodeSpec}
    (scheduled : (firstSources (layout I f n i normal))[site]? = some (id,N))
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (seen : ((st,some q),g,z) ∈ (markedLookahead I f R n i normal positive D L negate W plan
      t mask control memory state b site).support) :
    ∃ (w : Bits (width n)) (x : Bits n) (r : NodeRecord),
      tagAt I f n i normal site q = some ⟨id,PermutationDecoder.binary (width n) w,x⟩ ∧
      z = some (PermutationDecoder.binary (width n) w,V19LoggedFingerprint.fingerprint (d n) b g (f n x)) ∧
      r.index = List.ofFn w ∧ N.validRecord r = true ∧
      labelMatches ((A I f).primitives n) r (V19Parameters.pad (V19Parameters.inputWidth n (d n)) (f n x)) = true ∧
      nodeWire (layout I f n i normal) (V19MaskCandidates.sourceWire I.wire f n normal i t) id =
        some r.transcript := by
  obtain ⟨o,live,next⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨seed,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp next
  have base : o = (st,some q) := congrArg Prod.fst eq
  subst o
  obtain ⟨w,x,r,tag,idx,ok,label,wire⟩ := tagAt_checked I f R n i normal positive
    (V19LookaheadWitness.successful I f D R n i normal L negate positive W plan t mask control memory state live)
    scheduled clock
    (V19SourceMiss.lookahead_prefix I f D R n i normal L negate positive W plan t mask control memory state live)
  have found : (seed,(some q).bind fun q =>
      (tagAt I f n i normal site q).bind fun tag => fingerprintRecord f n b tag seed) = (g,z) :=
    congrArg Prod.snd eq
  obtain ⟨seedEq,recordEq⟩ := Prod.mk.inj found
  subst seed
  refine ⟨w,x,r,tag,?_,idx,ok,label,wire⟩
  simpa only [Option.bind_some,tag,fingerprintRecord] using recordEq.symm

/-- The marked value uses the same protected heavy bucket and the same
positivity test as a physical source record at this chronological slot. -/
theorem marked_heavy_positive {st} {q : Report C (F.width n)} {g : Seeds (d := d) n b}
    {z : Record (2^width n) (2^b)} {id sites padded estimates : ℕ} {N : NodeSpec}
    (slot : Fin padded) (same : slot.val = site) (realSource : slot.val < sites)
    (scheduled : (firstSources (layout I f n i normal))[site]? = some (id,N))
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (seen : ((st,some q),g,z) ∈ (markedLookahead I f R n i normal positive D L negate W plan
      t mask control memory state b site).support)
    (slack : ℕ) (estimate : Fin estimates) (repaired : Bool) :
    ∃ (w : Bits (width n)) (x : Bits n),
      tagAt I f n i normal site q = some ⟨id,PermutationDecoder.binary (width n) w,x⟩ ∧
      z = some (PermutationDecoder.binary (width n) w,V19LoggedFingerprint.fingerprint (d n) b g (f n x)) ∧
      let table := V19MaskCandidates.heavyTable (sites := sites) (indices := 2^width n) I.wire f n normal i slack t
      let index := PermutationDecoder.binary (width n) w
      (f n x ∈ table ⟨slot.val,realSource⟩ index ↔
        V19SourceHeavy.heavy (f n) (V19MaskCandidates.cut I.wire f n normal i slack) (f n x)) ∧
      (V19SourceHeavy.heavy (f n) (V19MaskCandidates.cut I.wire f n normal i slack) (f n x) →
        V19LoggedCandidates.readPositive table (V19LoggedFingerprint.fingerprint (d n) b)
          slot (some (estimate,g,z,repaired)) = some index.val) := by
  obtain ⟨w,x,r,tag,record,indexWord,valid,label,wire⟩ :=
    marked_checked I f R n i normal positive D L negate W plan t mask control memory state b site scheduled clock seen
  let table := V19MaskCandidates.heavyTable (sites := sites) (indices := 2^width n) I.wire f n normal i slack t
  let index := PermutationDecoder.binary (width n) w
  let sourceSlot : Fin sites := ⟨slot.val,realSource⟩
  have spot : (firstSources (layout I f n i normal))[sourceSlot.val]? = some (id,N) := by
    simpa only [sourceSlot,same] using scheduled
  have heavyIff := mem_table_iff I f n i normal sourceSlot spot slack t w x r indexWord valid label wire
  refine ⟨w,x,tag,record,heavyIff,fun heavy => ?_⟩
  have fp : V19LoggedFingerprint.fingerprint (d n) b g (f n x) ∈
      (table sourceSlot index).image (V19LoggedFingerprint.fingerprint (d n) b g) :=
    Finset.mem_image.mpr ⟨_,heavyIff.mpr heavy,rfl⟩
  simp only [record,V19LoggedCandidates.readPositive,Operations.observed,Option.map_some,dite_eq_left realSource]
  exact ite_eq_left fp

/-- The same marked trial after the native source-to-mask continuation,
fed the state returned by the stopped source recorder. -/
def fromSource
    (tape : Tape (A I f) n) (p : Row D)
    (root : V19SourceGuessEffect.Mask C → Plan Ω E (Bits (F.width n)) C.memory) :
    PMF (Option ((Stop (Ω := Ω) (E := E) (F := F) (C := C) n W × Option (Report C (F.width n))) ×
      Seeds (d := d) n b × Record (2^width n) (2^b))) :=
  (V19SourceGuessEffect.HRecorded I f n R normal i D tape p).bind fun
    | none => PMF.pure none
    | some m => (markedLookahead I f R n i normal positive D L negate W (root m)
        m.transcript m.packet m.control p.memory m.state b site).map some

/-- Erasing the fingerprint gives the actual native source-to-mask kernel
followed by the same measured root lookahead. A failed mask stays aborted. -/
theorem fromSource_erase
    (tape : Tape (A I f) n) (p : Row D)
    (root : V19SourceGuessEffect.Mask C → Plan Ω E (Bits (F.width n)) C.memory) :
    (fromSource I f R n i normal positive D L negate W b site tape p root).map (Option.map Prod.fst) =
      (V19SourceGuessEffect.H I f n R normal i ⟨tape,p.transcript,p.control,p.state⟩).bind fun
        | none => PMF.pure none
        | some m => (V19LookaheadWitness.experiment I f D R n i normal L negate positive W (root m)
          m.transcript m.packet m.control p.memory m.state).map some := by
  rw [fromSource,V19SourceGuessEffect.H_recorded I f n R normal i D tape p,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext m
  cases m with
  | none => exact PMF.pure_map _ _
  | some m =>
    have erase := marked_erase I f R n i normal positive D L negate W (root m)
      m.transcript m.packet m.control p.memory m.state b site
    simpa only [PMF.map_comp,Function.comp_def,Option.map_some] using
      congrArg (fun μ => μ.map some) erase

end Measured

end
end OwfCommit.V19HeavySourceContinuation
