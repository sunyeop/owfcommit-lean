import OwfCommit.Extraction.NativeResponseSectors

/-! Graph opening registers derived from the native finite response
workspace. The two answer sectors share a history tag but occupy separate
coordinates. The recorded edge is read directly in these coordinates. -/
namespace OwfCommit.NPResponseRegisters

open Matrix ProverResponseLaw ProverInstruments ResponseMeasurement
open ArgumentReduction HamiltonianProtocol RecordedConflict CircuitSoundness EdgeDephasing
open scoped Classical ComplexOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private OwfCommit.NativeResponseSectors.tag OwfCommit.NativeResponseSectors.output
  OwfCommit.NativeResponseSectors.coordinate OwfCommit.NativeResponseSectors.outLocal
  OwfCommit.NativeResponseSectors.tag_output OwfCommit.NativeResponseSectors.word
  OwfCommit.NativeResponseSectors.layout_read OwfCommit.NativeResponseSectors.density_local
  OwfCommit.NativeResponseSectors.rotation_local OwfCommit.NativeResponseSectors.local_mul
  OwfCommit.NativeResponseSectors.local_adjoint from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.ProverResponseLaw.Sectors.output_blocks OwfCommit.ProverResponseLaw.Sectors.block
  OwfCommit.ProverResponseLaw.insert_outside from OwfCommit.Arguments.Graph.ProverResponseLaw
open private OwfCommit.RecordedConflict.emptyCircuit OwfCommit.RecordedConflict.Data.selectedCircuit
  OwfCommit.RecordedConflict.ClassicalBlocks.sliceState_norm from OwfCommit.Recording.RecordedConflict

variable {K R : _} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {P : BitProtocol} {n size : ℕ}
  (index : Fin size ≃ (before U D A P n).support) (m : ℕ)

local notation "d₀" => NativeResponseSectors.dimension index
local notation "Q₀" => NativeResponseSectors.round index m
local notation "s₀" => NativeResponseSectors.sectors index m
local notation "tag₀" => OwfCommit.NativeResponseSectors.tag index
local notation "tagWord" => OwfCommit.NativeResponseSectors.word index

abbrev Capacity : Prop := ∀ i : Fin size, (edgeOrder (index i).val.graph.vertices).length ≤ m

/-- The actual graph and its complete commitment vector occupy one
classical prechallenge sector across both response spaces. -/
theorem packet_context (b : Bool) (j : Fin d₀) :
    SelectedWire.packet ((Q₀).layout b) j = ⟨(index (tag₀ j)).val.graph,
      (index (tag₀ j)).val.transcripts,tagWord b j⟩ := rfl

theorem packet_false_instance (b : Bool) (j : Fin d₀) :
    ∃ x ∈ (U.generate A n).support,
      (SelectedWire.packet ((Q₀).layout b) j).instanceGraph = D.target n x.statement :=
  NativeResponseSectors.selected_graph ((index (tag₀ j)).property)

theorem packet_response (b : Bool) (i : Fin size)
    (j : Fin (response U A P n b (index i).val).outDim) :
    SelectedWire.packet ((Q₀).layout b) ((s₀).output b ⟨i,j⟩) =
      (response U A P n b (index i).val).read j :=
  OwfCommit.NativeResponseSectors.layout_read index b i j

theorem packet_instrument_outcome (b : Bool) (i : Fin size) :
    let L := response U A P n b (index i).val
    ∀ (j : Fin L.dim) (a : Fin L.action.outcomes) (k : Fin (L.action.instrument.rank a)),
      SelectedWire.packet ((Q₀).layout b) ((s₀).output b
        ⟨i,InstrumentDilation.coordinate L.action.instrument (j,some ⟨a,k⟩)⟩) = L.packet a := by
  intro L j a k
  rw [packet_response,Response.read,Equiv.symm_apply_apply]

theorem rotation_sector (i j : Fin d₀) (live : ((Q₀).rotation : Operator d₀) i j ≠ 0) : tag₀ i = tag₀ j := by
  by_contra bad
  exact live (OwfCommit.NativeResponseSectors.rotation_local index i j bad)

theorem output_coherence (b : Bool) (i j : Fin d₀) (different : tag₀ i ≠ tag₀ j) :
    (Q₀).outputState b i j = 0 := by
  cases b
  · exact OwfCommit.NativeResponseSectors.density_local index i j different
  · exact OwfCommit.NativeResponseSectors.local_mul index
      (OwfCommit.NativeResponseSectors.local_mul index (OwfCommit.NativeResponseSectors.rotation_local index)
        (OwfCommit.NativeResponseSectors.density_local index))
      (OwfCommit.NativeResponseSectors.local_adjoint index (OwfCommit.NativeResponseSectors.rotation_local index))
      i j different

theorem output_outside (b : Bool) (i j : Fin d₀) (outside : i ∉ Set.range ((s₀).output b)) :
    (Q₀).outputState b i j = 0 := by
  rw [OwfCommit.ProverResponseLaw.Sectors.output_blocks s₀ b,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  unfold OwfCommit.ProverResponseLaw.Sectors.block
  have none (k : Fin (response U A P n b (index a).val).outDim) : i ≠ component ((s₀).output b) a k :=
    fun eq => outside ⟨⟨a,k⟩,eq.symm⟩
  rw [Matrix.smul_apply,OwfCommit.ProverResponseLaw.insert_outside _ _ _ _ none,smul_zero]

private theorem output_disjoint (j : Fin d₀) (left : j ∈ Set.range ((s₀).output false)) :
    j ∉ Set.range ((s₀).output true) := by
  rintro ⟨⟨i,a⟩,hit⟩
  obtain ⟨⟨k,b⟩,got⟩ := left
  have same := (OwfCommit.NativeResponseSectors.coordinate index).injective (hit.trans got.symm)
  have first := congrArg Sigma.fst same
  change i = k at first
  subst k
  have sameWord := (Sigma.mk.inj_iff.mp same).2.eq
  change finSumFinEquiv (.inr (finSumFinEquiv (.inr a))) =
    finSumFinEquiv (.inr (finSumFinEquiv (.inl b))) at sameWord
  have impossible := finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective sameWord))
  exact nomatch impossible

private theorem empty_word (b : Bool) (j : Fin d₀) (outside : j ∉ Set.range ((s₀).output b)) :
    ((Q₀).layout b).word j = [] := by
  change tagWord b j = []
  unfold OwfCommit.NativeResponseSectors.word
  exact dite_eq_right (show j ∉ Set.range (OwfCommit.NativeResponseSectors.output index b) from outside)

private theorem accepted_local (i j : Fin d₀) (different : tag₀ i ≠ tag₀ j) :
    (Q₀).accepted.state i j = 0 := by
  change selection (((Q₀).layout false).flag P n false) (Q₀).density i j = 0
  have zero : (Q₀).density i j = 0 := output_coherence index m false i j different
  simp only [selection,zero,ite_self]

private theorem accepted_flag (j : Fin d₀) (live : (Q₀).accepted.state j j ≠ 0) :
    ((Q₀).layout false).flag P n false j = true := by
  change selection (((Q₀).layout false).flag P n false) (Q₀).density j j ≠ 0 at live
  cases ok : ((Q₀).layout false).flag P n false j
  · simp only [selection,ok,Bool.false_and,Bool.false_eq_true,ite_false,ne_eq,not_true_eq_false] at live
  · rfl

private theorem accepted_cycle_blank (j : Fin d₀) (live : (Q₀).accepted.state j j ≠ 0) :
    ((Q₀).layout true).word j = [] := by
  apply empty_word index m true j
  apply output_disjoint index m j
  by_contra outside
  have ok := accepted_flag index m j live
  rw [Layout.flag,empty_word index m false j outside] at ok
  cases ok

/-- Conditioning on the classical graph history keeps the original
accepted density, including coherence of the full answer within that history. -/
def blocks : ClassicalBlocks (Q₀).accepted :=
  ⟨size,tag₀,accepted_local index m⟩

local notation "B₀" => blocks index m

private abbrev sector (x : (B₀).Slice) : Fin size := ((B₀).sliceParent x).2

private def representative (x : (B₀).Slice) : Fin d₀ := ((B₀).slice_has_coordinate x).choose

private theorem representative_tag (x : (B₀).Slice) : tag₀ (representative index m x) = sector index m x :=
  ((B₀).slice_has_coordinate x).choose_spec.1

private theorem representative_pattern (x : (B₀).Slice) :
    basisPattern (Q₀).accepted (representative index m x) = (B₀).slicePattern x :=
  ((B₀).slice_has_coordinate x).choose_spec.2.1

private theorem representative_live (x : (B₀).Slice) :
    (Q₀).accepted.state (representative index m x) (representative index m x) ≠ 0 :=
  ((B₀).slice_has_coordinate x).choose_spec.2.2

private def fullAt (i : Fin size) (j : Fin d₀) : FullResponse (index i).val.graph.vertices :=
  if same : tag₀ j = i then
    cast (congrArg (fun k => FullResponse (index k).val.graph.vertices) same) (((Q₀).layout false).full.response j)
  else ⟨Equiv.refl _,fun _ => []⟩

private theorem fullAt_current (j : Fin d₀) :
    fullAt index m (tag₀ j) j = ((Q₀).layout false).full.response j := by
  simp [fullAt]

private theorem validAt (i : Fin size) (j : Fin d₀) (same : tag₀ j = i)
    (live : (Q₀).accepted.state j j ≠ 0) :
    checkFull P n (index i).val.graph.graph (index i).val.transcripts (fullAt index m i j) = true := by
  subst i
  rw [fullAt_current]
  change ((Q₀).layout false).full.accepted P n j = true
  exact ((Q₀).layout false).full_valid P n j (accepted_flag index m j live)

private theorem padded_lookup {h : ℕ} (bound : (edgeOrder h).length ≤ m) (e : Edge h) :
    (edgeOrder h)[(paddedEdgeSlot bound e).val]? = some e := by
  have inside := List.idxOf_lt_length_of_mem (mem_edgeOrder e)
  exact List.getElem?_eq_some_iff.mpr ⟨inside,List.getElem_idxOf inside⟩

private theorem edgeOrder_nodup (h : ℕ) : (edgeOrder h).Nodup := by
  let choose (u v : Fin h) : Option (Edge h) := if huv : u < v then some ⟨(u,v),huv⟩ else none
  let row (u : Fin h) := (List.finRange h).filterMap (choose u)
  have pair (u v : Fin h) (e : Edge h) (hit : e ∈ choose u v) : e.val = (u,v) := by
    unfold choose at hit
    split at hit
    · simp at hit
      exact congrArg Subtype.val hit.symm
    · simp at hit
  change ((List.finRange h).flatMap row).Nodup
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_finRange h).filterMap ?_,(List.nodup_finRange h).imp ?_⟩
  · intro v v' e left right
    exact congrArg Prod.snd ((pair u v e left).symm.trans (pair u v' e right))
  · intro u v different
    apply List.disjoint_left.mpr
    intro e left right
    obtain ⟨w,_,hw⟩ := List.mem_filterMap.mp left
    obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp right
    exact different (congrArg Prod.fst ((pair u w e hw).symm.trans (pair v z e hz)))

private theorem slot_of_lookup {h : ℕ} (bound : (edgeOrder h).length ≤ m) (j : Fin m) (e : Edge h)
    (hit : (edgeOrder h)[j.val]? = some e) : paddedEdgeSlot bound e = j := by
  obtain ⟨i,eq⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨k,eq'⟩ := List.getElem?_eq_some_iff.mp (padded_lookup m bound e)
  exact Fin.ext ((edgeOrder_nodup h).getElem_inj_iff.mp (eq'.trans eq.symm))

private def graphAt (i : Fin size) (j : Fin d₀) : Graph (index i).val.graph.vertices :=
  relabelGraph (fullAt index m i j).π (index i).val.graph.graph

private theorem round_basisPattern {d M : ℕ} (Q : Round P n d M) (j : Fin d) (s : Fin M) :
    basisPattern Q.accepted j s = (Q.layout false).full.labels.measuredBit s j := rfl

private theorem basisPattern_at (i : Fin size) (j : Fin d₀) (same : tag₀ j = i) (s : Fin m) :
    basisPattern (Q₀).accepted j s = (((edgeOrder (index i).val.graph.vertices)[s.val]?).map
      (graphAt index m i j)).getD false := by
  subst i
  let F := ((Q₀).layout false).full
  have slot : F.slot j s = (edgeOrder (index (tag₀ j)).val.graph.vertices)[s.val]? := rfl
  have bit : graphAt index m (tag₀ j) j = relabelGraph (F.response j).π (F.graph j) := by
    rw [graphAt,fullAt_current]
    rfl
  rw [round_basisPattern]
  change F.labels.measuredBit s j = _
  simp only [Labels.measuredBit,FullBasis.labels,slot,bit]
  cases (edgeOrder (index (tag₀ j)).val.graph.vertices)[s.val]? <;> rfl

variable (fits : Capacity index m)

/-- The full-answer representative is a supported accepted coordinate of
this slice. Its graph and commitments come from the native prepared index. -/
def metadata (x : (B₀).Slice) : History P n d₀ m :=
  let i := sector index m x
  let j := representative index m x
  History.ofWire P n (index i).val.graph.graph (NativeResponseSectors.sector_nonHamiltonian index i)
    (index i).val.transcripts (fullAt index m i j)
    (validAt index m i j (representative_tag index m x) (representative_live index m x))
    (paddedEdgeSlot (fits i)) (((Q₀).layout true).word) 0 (by simp)

theorem recorded (x : (B₀).Slice) : (metadata index m fits x).pattern = (B₀).slicePattern x := by
  let i := sector index m x
  let H := metadata index m fits x
  let j := representative index m x
  funext s
  have observed := congrFun (representative_pattern index m x) s
  rw [basisPattern_at index m i j (representative_tag index m x) s] at observed
  change H.pattern s = _
  cases slot : (edgeOrder (index i).val.graph.vertices)[s.val]? with
  | none =>
    rw [slot] at observed
    refine (History.pattern_missing H s ?_).trans observed
    intro e eq
    have hw := padded_lookup m (fits i) e
    change paddedEdgeSlot (fits i) e = s at eq
    rw [eq,slot] at hw
    cases hw
  | some e =>
    have eq := slot_of_lookup m (fits i) s e slot
    change H.slot e = s at eq
    exact (congrArg H.pattern eq).symm.trans ((History.pattern_at H e).trans
      (by change graphAt index m i j e = _
          simpa only [slot,Option.map_some,Option.getD_some] using observed))

private def cycleAt (i : Fin size) (j : Fin d₀) : CycleResponse (index i).val.graph.vertices :=
  cycleFromWire (index i).val.graph.vertices (((Q₀).layout true).word j)

private def edgeBit (i : Fin size) (e : Edge (index i).val.graph.vertices) (j : Fin d₀) : Bool :=
  decide (e ∈ (cycleAt index m i j).cycle)

private def edgeWitness (i : Fin size) (e : Edge (index i).val.graph.vertices) (j : Fin d₀) : Message :=
  if h : e ∈ (cycleAt index m i j).cycle then (cycleAt index m i j).witness ⟨e,h⟩
  else (fullAt index m i j).witness e

private theorem edge_source (x : (B₀).Slice) (e : Edge (index (sector index m x)).val.graph.vertices)
    (zero : relabelGraph (metadata index m fits x).full.π (metadata index m fits x).graph e = false)
    (j : Fin d₀) (hj : (B₀).sliceState x j ≠ 0) :
    edgeBit index m (sector index m x) e j = false ∧
      P.verify n ((index (sector index m x)).val.transcripts e) false
        (edgeWitness index m (sector index m x) e j) = true := by
  let i := sector index m x
  obtain ⟨same,pat,live⟩ := (B₀).sliceState_support x j hj
  have empty := accepted_cycle_blank index m j live
  have miss : e ∉ (cycleAt index m i j).cycle := by
    unfold cycleAt
    rw [empty]
    exact Finset.notMem_empty e
  have flag := of_decide_eq_true (validAt index m i j same live) e
  have bit : graphAt index m i j e = false := by
    have h := congrFun pat (paddedEdgeSlot (fits i) e)
    rw [basisPattern_at index m i j same,padded_lookup m (fits i) e,← recorded index m fits x] at h
    exact h.trans ((History.pattern_at (metadata index m fits x) e).trans zero)
  have okBit : edgeBit index m i e j = false := decide_eq_false miss
  refine ⟨okBit,?_⟩
  rw [edgeWitness,dite_eq_right miss]
  change P.verify n ((index i).val.transcripts e) (graphAt index m i j e)
    ((fullAt index m i j).witness e) = true at flag
  rw [bit] at flag
  exact flag

/-- Source and target opening labels coexist on the existing flat basis.
The source occupies the full sector, and the marked cycle openings occupy
the cycle sector, so neither coordinate permutation needs additional space. -/
def route (x : (B₀).Slice) (e : Edge (metadata index m fits x).vertices)
    (zero : relabelGraph (metadata index m fits x).full.π (metadata index m fits x).graph e = false) :
    Routing ((B₀).history x (metadata index m fits x)) e where
  input := Equiv.refl _
  output := Equiv.refl _
  bit := edgeBit index m (sector index m x) e
  witness := edgeWitness index m (sector index m x) e
  source j live := edge_source index m fits x e zero j live
  target j he := ⟨decide_eq_true he,by exact dite_eq_left he⟩

private theorem decoded (x : (B₀).Slice) (j : Fin d₀)
    (live : (((Q₀).rotation : Operator d₀) *ᵥ (B₀).sliceState x) j ≠ 0) :
    ((Q₀).layout true).flag P n true j = (metadata index m fits x).accept j := by
  have same := (B₀).evolved_key ((Q₀).rotation : Operator d₀) tag₀
    (fun i j hn => by by_contra bad; exact hn (OwfCommit.NativeResponseSectors.rotation_local index i j bad)) x j live
  change GraphWire.checkWire P n (index (tag₀ j)).val.graph.graph (index (tag₀ j)).val.transcripts true
    (((Q₀).layout true).word j) = (metadata index m fits x).accept j
  rw [same]
  exact (cycleFromWire_check P n _ _ _).symm

def registers : Registers Q₀ where
  blocks := B₀
  metadata := metadata index m fits
  route := route index m fits
  recorded := recorded index m fits
  decode h j live := decoded index m fits ((B₀).sliceIndex h) j live

private def chosenEdge (s : Fin m) (key : (B₀).PublicKey) : Option (Edge (index key.1).val.graph.vertices) :=
  if key.2 s then none else (edgeOrder (index key.1).val.graph.vertices)[s.val]?

private theorem chosen_iff (s : Fin m) (x : (B₀).Slice) (e : Edge (metadata index m fits x).vertices) :
    chosenEdge index m s ((B₀).sliceKey x) = some e ↔
      (metadata index m fits x).slot e = s ∧
        relabelGraph (metadata index m fits x).full.π (metadata index m fits x).graph e = false := by
  let i := sector index m x
  let H := metadata index m fits x
  change (if (B₀).slicePattern x s then none else (edgeOrder (index i).val.graph.vertices)[s.val]?) = some e ↔ _
  rw [← congrFun (recorded index m fits x) s]
  change (if H.pattern s then none else (edgeOrder (index i).val.graph.vertices)[s.val]?) = some e ↔ _
  constructor
  · intro h
    by_cases zero : H.pattern s = false
    · simp only [zero,Bool.false_eq_true,ite_false] at h
      have slot : H.slot e = s := slot_of_lookup m (fits i) s e h
      exact ⟨slot,(H.pattern_at e).symm.trans (slot ▸ zero)⟩
    · have one : H.pattern s = true := Bool.eq_true_of_not_eq_false zero
      simp only [one,ite_true,reduceCtorEq] at h
  · rintro ⟨slot,zero⟩
    have pattern : H.pattern s = false := slot ▸ (H.pattern_at e).trans zero
    simp only [pattern,Bool.false_eq_true,ite_false]
    change paddedEdgeSlot (fits i) e = s at slot
    exact slot ▸ padded_lookup m (fits i) e

private def programFor (i : Fin size) : Option (Edge (index i).val.graph.vertices) → ControlProgram P n
  | none => ⟨0,[],Fin.elim0,Fin.elim0,false,1⟩
  | some e => ⟨d₀,(index i).val.transcripts e,edgeBit index m i e,edgeWitness index m i e,false,(Q₀).rotation⟩

/-- The control program depends on the observed graph sector and adjacency
pattern. A true or unused slot gives the empty opening test. -/
def program (s : Fin m) (key : (B₀).PublicKey) : ControlProgram P n :=
  programFor index m key.1 (chosenEdge index m s key)

theorem program_padded (s : Fin m) (key : (B₀).PublicKey)
    (missing : (edgeOrder (index key.1).val.graph.vertices)[s.val]? = none) :
    (program index m s key).dim = 0 := by
  simp only [program,chosenEdge,missing,ite_self,programFor]

theorem program_real_zero (s : Fin m) (key : (B₀).PublicKey) (e : Edge (index key.1).val.graph.vertices)
    (atSlot : (edgeOrder (index key.1).val.graph.vertices)[s.val]? = some e) (zero : key.2 s = false) :
    (program index m s key).transcript = (index key.1).val.transcripts e := by
  simp only [program,chosenEdge,atSlot,zero,Bool.false_eq_true,ite_false,programFor]

private def extractFor (i : Fin size) : (e : Option (Edge (index i).val.graph.vertices)) →
    Fin (programFor index m i e).dim ↪ Fin d₀
  | none => ⟨Fin.elim0,fun i => i.elim0⟩
  | some _ => Function.Embedding.refl _

def extract (s : Fin m) (key : (B₀).PublicKey) : Fin (program index m s key).dim ↪ Fin d₀ :=
  extractFor index m key.1 (chosenEdge index m s key)

private def inputFor (s : Fin m) (x : (B₀).Slice) :
    (e : Option (Edge (index (sector index m x)).val.graph.vertices)) →
      chosenEdge index m s ((B₀).sliceKey x) = e → (programFor index m (sector index m x) e).Input
  | none, _ => ⟨Fin.elim0,by
      change ‖(WithLp.toLp 2 (Fin.elim0 : Fin 0 → ℂ) : OpeningSpace 0)‖ ^ 2 ≤ 1
      simp [EuclideanSpace.norm_sq_eq],fun j => j.elim0⟩
  | some e, chosen =>
    { state := (B₀).sliceState x
      subnormalized := by rw [OwfCommit.RecordedConflict.ClassicalBlocks.sliceState_norm B₀ x]; norm_num
      supported := fun j bad => by
        by_contra live
        have ok := edge_source index m fits x e ((chosen_iff index m fits s x e).mp chosen).2 j live
        simp [programFor,ok.1,ok.2] at bad }

def input (s : Fin m) (x : (B₀).Slice) : (program index m s ((B₀).sliceKey x)).Input :=
  inputFor index m fits s x (chosenEdge index m s ((B₀).sliceKey x)) rfl

private theorem input_state (s : Fin m) (x : (B₀).Slice) :
    (input index m fits s x).state = (B₀).sliceState x ∘ extract index m s ((B₀).sliceKey x) := by
  let i := sector index m x
  have exact_state (e : Option (Edge (index i).val.graph.vertices))
      (chosen : chosenEdge index m s ((B₀).sliceKey x) = e) :
      (inputFor index m fits s x e chosen).state = (B₀).sliceState x ∘ extractFor index m i e := by
    cases e with
    | none => funext j; exact j.elim0
    | some _ => rfl
  exact exact_state _ rfl

private theorem selectedCircuit_eq (s : Fin m) (h : Fin (Fintype.card (B₀).Slice)) :
    let data := (B₀).data (Q₀).rotation (metadata index m fits) (route index m fits)
    let x := (B₀).sliceIndex h
    OwfCommit.RecordedConflict.Data.selectedCircuit data s h =
      (program index m s ((B₀).sliceKey x)).circuit (input index m fits s x) := by
  let x := (B₀).sliceIndex h
  let H := metadata index m fits x
  let data := (B₀).data (Q₀).rotation (metadata index m fits) (route index m fits)
  have reduced (e : Option (Edge H.vertices)) (chosen : chosenEdge index m s ((B₀).sliceKey x) = e) :
      OwfCommit.RecordedConflict.Data.selectedCircuit data s h =
        (programFor index m (sector index m x) e).circuit (inputFor index m fits s x e chosen) := by
    unfold OwfCommit.RecordedConflict.Data.selectedCircuit
    change (if zero : H.zeroSlot s then
        (route index m fits x (Classical.choose zero) (Classical.choose_spec zero).2).circuit (Q₀).rotation
      else OwfCommit.RecordedConflict.emptyCircuit P n) = _
    cases e with
    | none =>
      have absent : ¬ H.zeroSlot s := by
        rintro ⟨e,slot,zero⟩
        have hit := (chosen_iff index m fits s x e).mpr ⟨slot,zero⟩
        rw [chosen] at hit
        cases hit
      rw [dite_eq_right absent]
      rfl
    | some e =>
      have conditions := (chosen_iff index m fits s x e).mp chosen
      have live : H.zeroSlot s := ⟨e,conditions.1,conditions.2⟩
      rw [dite_eq_left live]
      have he : Classical.choose live = e :=
        H.slot.injective ((Classical.choose_spec live).1.trans conditions.1.symm)
      have compares (a : Edge H.vertices) (z : relabelGraph H.full.π H.graph a = false) (same : a = e) :
          (route index m fits x a z).circuit (Q₀).rotation =
            (programFor index m (sector index m x) (some e)).circuit
              (inputFor index m fits s x (some e) chosen) := by
        subst a
        rfl
      exact compares _ _ he
  exact reduced _ rfl

/-- Assemble the concrete response registers and the per-public-record
opening analysis. Only the public edge capacity is needed here. -/
def length (positive : 0 < m) : Length P n m where
  positive := positive
  dim := d₀
  round := Q₀
  registers := registers index m fits
  program := program index m
  input := input index m fits
  extract := extract index m
  extract_state := input_state index m fits
  routing e h := selectedCircuit_eq index m fits e h

def openingCircuit (positive : 0 < m) (bound : Capacity index m) : NativeResponseSectors.OpeningCircuit Q₀ :=
  ⟨length index m bound positive,rfl⟩

end
end OwfCommit.NPResponseRegisters
