import V19NPScreenedFactors

/-! The actual abort and honest fallback paths contribute no coherence
between distinct opening bits in the graph test. -/
namespace OwfCommit.V19NPFallbackGap

open Matrix ArgumentReduction ProverResponseLaw ProverInstruments HamiltonianProtocol
open ResponseMeasurement EdgeDephasing RecordedConflict CircuitSoundness
open scoped Classical ComplexOrder MatrixOrder

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1800
set_option allowUnsafeReducibility true

open private OwfCommit.V19NPGraphPreparation.Choice OwfCommit.V19NPGraphPreparation.EdgeChoice
  OwfCommit.V19NPGraphPreparation.place OwfCommit.V19NPGraphPreparation.branchKraus
  OwfCommit.V19NPGraphPreparation.edgeKraus OwfCommit.V19NPGraphPreparation.recordProjector
  OwfCommit.V19NPGraphPreparation.keyMatch OwfCommit.V19NPGraphPreparation.extractBasis
  OwfCommit.V19NPGraphPreparation.eligible OwfCommit.V19NPGraphPreparation.earlier from V19NPGraphPreparation
open private OwfCommit.OpeningMixture.coords OwfCommit.OpeningMixture.branch from OpeningMixture
open private OwfCommit.V19HeavyOpeningMap.inject from V19HeavyOpeningMap
open private OwfCommit.CircuitSoundness.Length.controlledTest from CircuitSoundness
open private OwfCommit.RecordedConflict.ControlProgram.coord from RecordedConflict
open private OwfCommit.NativeResponseSectors.word OwfCommit.NativeResponseSectors.output from NativeResponseSectors
open private OwfCommit.V19NPResponseRegisters.output_disjoint OwfCommit.V19NPResponseRegisters.chosenEdge
  OwfCommit.V19NPResponseRegisters.programFor OwfCommit.V19NPResponseRegisters.extractFor
  OwfCommit.V19NPResponseRegisters.edgeBit OwfCommit.V19NPResponseRegisters.cycleAt from V19NPResponseRegisters

attribute [local reducible] V19NPResponseRegisters.length NativeResponseSectors.sectors
  OwfCommit.V19NPResponseRegisters.programFor

private def basis {d : ℕ} (a : ℕ) (x : Fin d) : Matrix (Fin d) (Fin a) ℂ :=
  fun j _ => if j = x then 1 else 0

private theorem insert_basis {d e a : ℕ} (f : Fin d ↪ Fin e) (x : Fin d) :
    ProverResponseLaw.insert f * basis a x = basis a (f x) := by
  ext j k : 1
  simp only [Matrix.mul_apply, basis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ProverResponseLaw.insert]

private theorem project_basis {a d : ℕ} (p : Fin d → Bool) (x : Fin d) :
    selectionProjector p * basis a x = if p x then basis a x else 0 := by
  ext j k : 1
  rw [selectionProjector, Matrix.diagonal_mul]
  by_cases h : j = x
  · subst j
    cases p x <;> simp [basis]
  · cases p x <;> simp [basis,h]

private def Rows {d a : ℕ} (bit : Fin d → Bool) (b : Bool) (B : Matrix (Fin d) (Fin a) ℂ) : Prop :=
  ∀ j, bit j ≠ b → ∀ k, B j k = 0

private theorem rows_basis {d a : ℕ} (bit : Fin d → Bool) (x : Fin d) :
    Rows bit (bit x) (basis a x) := by
  intro j h k
  have ne : j ≠ x := fun e => h (congrArg bit e)
  simp [basis,ne]

private theorem rows_scale {d a : ℕ} {bit : Fin d → Bool} {b : Bool}
    {B : Matrix (Fin d) (Fin a) ℂ} (h : Rows bit b B) (x : ℝ) : Rows bit b (x • B) := by
  intro j hj k
  simp only [Matrix.smul_apply,h j hj k,smul_zero]

private theorem rows_place {ι : Type} [Fintype ι] (T : ι → OpeningTest) (i : ι) {a : ℕ}
    {b : Bool} {B : Matrix (Fin (T i).dim) (Fin a) ℂ} (h : Rows (T i).bit b B) :
    Rows (fun j => (T (OwfCommit.OpeningMixture.coords T j).1).bit
      (OwfCommit.OpeningMixture.coords T j).2) b (OwfCommit.V19NPGraphPreparation.place T i * B) := by
  intro j hj k
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  change (if OwfCommit.OpeningMixture.coords T j = ⟨i,r⟩ then 1 else 0) * B r k = 0
  split
  · rename_i same
    change (T (OwfCommit.OpeningMixture.coords T j).1).bit (OwfCommit.OpeningMixture.coords T j).2 ≠ b at hj
    rw [same] at hj
    rw [h r hj k,mul_zero]
  · exact zero_mul _

private theorem rows_path {d a : ℕ} {bit : Fin d → Bool} {b : Bool}
    {B : Matrix (Fin d) (Fin a) ℂ} (h : Rows bit b B) (ρ : Operator a) (u v : Fin d)
    (different : bit u ≠ bit v) : (B * ρ * Bᴴ) u v = 0 := by
  by_cases hu : bit u = b
  · have hv : bit v ≠ b := fun hv => different (hu.trans hv.symm)
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,h v hv,star_zero,mul_zero,Finset.sum_const_zero]
  · simp only [Matrix.mul_apply,h u hu,zero_mul,Finset.sum_const_zero]

private theorem constant_basis (G : GraphInstance) (t : Commitments G.vertices) (w : Message) :
    let L := Response.constant G t w
    ∃ j, L.dilation = basis L.dim j := by
  let L := Response.constant G t w
  let I := L.action.instrument
  let o : Σ i : Fin L.action.outcomes, Fin (I.rank i) := ⟨(0 : Fin 1),(0 : Fin 1)⟩
  let z : Fin L.dim := (0 : Fin 1)
  let c := InstrumentDilation.coordinate I
  change ∃ j, L.dilation = basis L.dim j
  refine ⟨c (z,some o),?_⟩
  ext j a : 1
  obtain ⟨⟨u,r⟩,rfl⟩ := c.surjective j
  have eu : u = z := Fin.eq_zero u
  subst u
  change InstrumentDilation.embed I (c (z,r)) a = _
  rw [show c = InstrumentDilation.coordinate I from rfl,InstrumentDilation.embed_coordinate]
  cases r with
  | none =>
    change 0 = if InstrumentDilation.coordinate I (z,none) = InstrumentDilation.coordinate I (z,some o)
      then 1 else 0
    simp
  | some k =>
    have same : k = o := by
      rcases k with ⟨k,l⟩
      have hk : k = (0 : Fin 1) := Fin.eq_zero k
      subst k
      have hl : l = (0 : Fin 1) := Fin.eq_zero l
      subst l
      rfl
    subst k
    change (1 : Operator 1) 0 a = if _ then 1 else 0
    rw [Fin.eq_zero a]
    simp

section Fallback

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {P : BitProtocol} {n size : ℕ}
  (index : Fin size ≃ (before U D A P n).support) (m : ℕ)

local notation "d₀" => NativeResponseSectors.dimension index
local notation "Q₀" => NativeResponseSectors.round index m
local notation "S₀" => NativeResponseSectors.sectors index m
local notation "out₀" => fun b i => component (OwfCommit.NativeResponseSectors.output index b) i
local notation "Res₀" => fun b i => response U A P n b (index i).val
local notation "C₀" => fun b i => ProverResponseLaw.insert (out₀ b i) * (Res₀ b i).dilation

private theorem fallback_response_basis (b : Bool) {p : Prepared (U.machines.Memory A n) P n}
    {G : GraphInstance} {π : Relabeling G.vertices} {s : Edge G.vertices → Bits (P.senderCoins n)}
    {r : Edge G.vertices → Bits (P.receiverCoins n)} (fallback : p = .fallback G π s r) :
    ∃ x, (response U A P n b p).dilation = basis (response U A P n b p).dim x := by
  subst p
  exact constant_basis G (honestCommit P n G.graph π s r)
    (if b then [] else GraphWire.encode (.full (honestFullResponse P n G.graph π s r)))

private theorem fallback_response_blank {p : Prepared (U.machines.Memory A n) P n}
    {G : GraphInstance} {π : Relabeling G.vertices} {s : Edge G.vertices → Bits (P.senderCoins n)}
    {r : Edge G.vertices → Bits (P.receiverCoins n)} (fallback : p = .fallback G π s r)
    (j : Fin (response U A P n true p).outDim) : ((response U A P n true p).read j).word = [] := by
  subst p
  unfold Response.read
  split <;> rfl

private theorem rotation_columns (i : Fin size) :
    ((Q₀).rotation : Operator d₀) * C₀ false i = C₀ true i := by
  have before := (S₀).operation false i
  have after := (S₀).operation true i
  change ((S₀).full : Operator d₀) * ProverResponseLaw.insert (component (S₀).input i) = C₀ false i at before
  change ((Q₀).rotation : Operator d₀) * ((S₀).full : Operator d₀) *
    ProverResponseLaw.insert (component (S₀).input i) = C₀ true i at after
  rwa [Matrix.mul_assoc,before] at after

private theorem blank_full (i : Fin size) (x : Fin (Res₀ false i).outDim) :
    ((Q₀).layout true).word (out₀ false i x) = [] := by
  have outside := OwfCommit.V19NPResponseRegisters.output_disjoint index m (out₀ false i x)
    (show out₀ false i x ∈ Set.range (OwfCommit.NativeResponseSectors.output index false) from ⟨⟨i,x⟩,rfl⟩)
  change (OwfCommit.NativeResponseSectors.word index true (out₀ false i x)) = []
  exact dite_eq_right outside

private theorem bit_blank (k : Fin size) (e : Edge (index k).val.graph.vertices) (j : Fin d₀)
    (blank : ((Q₀).layout true).word j = []) :
    OwfCommit.V19NPResponseRegisters.edgeBit index m k e j = false := by
  unfold OwfCommit.V19NPResponseRegisters.edgeBit OwfCommit.V19NPResponseRegisters.cycleAt
  rw [blank]
  exact decide_eq_false (Finset.notMem_empty e)

private theorem controlled_rows (G : ControlProgram P n) {a : ℕ}
    (B : Matrix (Fin G.dim) (Fin a) ℂ) (original : Rows G.bit false B)
    (rotated : Rows G.bit false ((G.U : Operator G.dim) * B)) :
    Rows (fun j => Sum.elim G.bit G.bit (G.coord j)) false (G.preparation * B) := by
  intro j bad k
  change Sum.elim G.bit G.bit (G.coord j) ≠ false at bad
  cases h : G.coord j with
  | inl x =>
    rw [h] at bad
    have entry : (G.preparation * B) j k = ((1 : Operator G.dim) * B) x k := by
      simp only [Matrix.mul_apply,ControlProgram.preparation,Matrix.of_apply,h,Sum.elim_inl]
    rw [entry,Matrix.one_mul]
    exact original x bad k
  | inr x =>
    rw [h] at bad
    have entry : (G.preparation * B) j k = ((G.U : Operator G.dim) * B) x k := by
      simp only [Matrix.mul_apply,ControlProgram.preparation,Matrix.of_apply,h,Sum.elim_inr]
    exact entry.trans (rotated x bad k)

private theorem program_rows (k i : Fin size)
    (x : Fin (Res₀ false i).outDim) (y : Fin (Res₀ true i).outDim)
    (full : C₀ false i = basis (Res₀ false i).dim (out₀ false i x))
    (cycle : C₀ true i = basis (Res₀ true i).dim (out₀ true i y))
    (blank : ((Q₀).layout true).word (out₀ true i y) = [])
    (keep : Fin d₀ → Bool) (o : Option (Edge (index k).val.graph.vertices)) :
    let G := OwfCommit.V19NPResponseRegisters.programFor index m k o
    Rows (fun j => Sum.elim G.bit G.bit (G.coord j)) false
      (G.preparation * (ProverResponseLaw.insert (OwfCommit.V19NPResponseRegisters.extractFor index m k o))ᴴ *
        selectionProjector keep * C₀ false i) := by
  cases o with
  | none =>
    let G := OwfCommit.V19NPResponseRegisters.programFor index m k none
    change Rows (fun j => Sum.elim G.bit G.bit (G.coord j)) false _
    intro j _ _
    exact ((G.coord j).elim Fin.elim0 Fin.elim0)
  | some e =>
    let G := OwfCommit.V19NPResponseRegisters.programFor index m k (some e)
    change Rows (fun j => Sum.elim G.bit G.bit (G.coord j)) false
      (G.preparation * (ProverResponseLaw.insert (Function.Embedding.refl (Fin d₀)))ᴴ *
        selectionProjector keep * C₀ false i)
    have identity : ProverResponseLaw.insert (Function.Embedding.refl (Fin d₀)) = 1 := by
      ext a b : 1
      simp only [ProverResponseLaw.insert,Function.Embedding.refl_apply,Matrix.one_apply]
    have projected : selectionProjector keep * C₀ false i =
        if keep (out₀ false i x) then C₀ false i else 0 := by
      rw [full,project_basis]
    simp only [identity,Matrix.conjTranspose_one,Matrix.mul_one,Matrix.mul_assoc,projected]
    cases keep (out₀ false i x)
    · simp only [Bool.false_eq_true,ite_false,Matrix.mul_zero]
      exact fun _ _ _ => rfl
    · simp only [ite_true]
      apply controlled_rows G
      · apply Eq.mpr (congrArg (Rows G.bit false) full)
        have bit : G.bit (out₀ false i x) = false := bit_blank index m k e _ (blank_full index m i x)
        simpa only [bit] using (rows_basis (a := (Res₀ false i).dim) G.bit (out₀ false i x))
      · change Rows G.bit false (((Q₀).rotation : Operator d₀) * C₀ false i)
        apply Eq.mpr (congrArg (Rows G.bit false) ((rotation_columns index m i).trans cycle))
        have bit : G.bit (out₀ true i y) = false := bit_blank index m k e _ blank
        simpa only [bit] using (rows_basis (a := (Res₀ true i).dim) G.bit (out₀ true i y))

variable (capacity : V19NPResponseRegisters.Capacity index m) (positive : 0 < m)

local notation "L₀" => V19NPResponseRegisters.length index m capacity positive
local notation "leaf[" e "]" => OwfCommit.CircuitSoundness.Length.controlledTest L₀ e
local notation "branches" => OwfCommit.OpeningMixture.branch (Q₀).accepted.coherent (L₀).recordedTest

private theorem recorded_rows (s : Fin m) (k : Fin ((L₀).publicRecords s).size) (i : Fin size)
    (x : Fin (Res₀ false i).outDim) (y : Fin (Res₀ true i).outDim)
    (full : C₀ false i = basis (Res₀ false i).dim (out₀ false i x))
    (cycle : C₀ true i = basis (Res₀ true i).dim (out₀ true i y))
    (blank : ((Q₀).layout true).word (out₀ true i y) = []) :
    Rows (leaf[s] k).bit false (V19NPGraphPreparation.recordedKraus L₀ s k * C₀ false i) := by
  let key := (L₀).registers.blocks.publicIndex k
  let G := V19NPResponseRegisters.program index m s key
  simp only [V19NPGraphPreparation.recordedKraus,Matrix.smul_mul]
  apply rows_scale
  change Rows (fun j => Sum.elim G.bit G.bit (G.coord j)) false
    (G.preparation * (ProverResponseLaw.insert (V19NPResponseRegisters.extract index m s key))ᴴ *
      selectionProjector (fun j => ((Q₀).layout false).flag P n false j &&
        OwfCommit.V19NPGraphPreparation.keyMatch L₀ key j) * C₀ false i)
  exact program_rows index m key.1 i x y full cycle blank _
    (OwfCommit.V19NPResponseRegisters.chosenEdge index m s key)

private theorem branch_rows (c : OwfCommit.V19NPGraphPreparation.Choice L₀) (i : Fin size)
    {G : GraphInstance} {π : Relabeling G.vertices} {r : Edge G.vertices → Bits (P.senderCoins n)}
    {t : Edge G.vertices → Bits (P.receiverCoins n)} (fallback : (index i).val = .fallback G π r t) :
    ∃ b, Rows (branches c.1).bit b
      (OwfCommit.V19NPGraphPreparation.branchKraus L₀ c.1 c.2 * C₀ false i) := by
  obtain ⟨x,hx⟩ := fallback_response_basis false fallback
  obtain ⟨y,hy⟩ := fallback_response_basis true fallback
  have full : C₀ false i = basis (Res₀ false i).dim (out₀ false i x) := by
    change ProverResponseLaw.insert (out₀ false i) * (Res₀ false i).dilation = _
    rw [hx,insert_basis]
  have cycle : C₀ true i = basis (Res₀ true i).dim (out₀ true i y) := by
    change ProverResponseLaw.insert (out₀ true i) * (Res₀ true i).dilation = _
    rw [hy,insert_basis]
  have blank : ((Q₀).layout true).word (out₀ true i y) = ((Res₀ true i).read y).word := by
    exact congrArg SelectedWire.Packet.word ((S₀).wire true i y)
  have empty : ((Q₀).layout true).word (out₀ true i y) = [] :=
    blank.trans (fallback_response_blank fallback y)
  rcases c with ⟨⟨b,s⟩,k⟩
  cases b with
  | false =>
    let bit := ((Q₀).accepted.coherent s).bit
    let p : Fin d₀ → Bool := fun j => OwfCommit.V19NPGraphPreparation.eligible Q₀ s j &&
      decide (OwfCommit.V19NPGraphPreparation.earlier Q₀ s j = (Fintype.equivFin _).symm k)
    refine ⟨bit (out₀ false i x),?_⟩
    change Rows bit (bit (out₀ false i x)) (selectionProjector p * C₀ false i)
    rw [full,project_basis]
    cases p (out₀ false i x)
    · simp only [Bool.false_eq_true,ite_false]
      exact fun _ _ _ => rfl
    · simp only [ite_true]
      exact rows_basis bit _
  | true =>
    refine ⟨false,?_⟩
    change Rows ((L₀).recordedTest s).bit false
      ((OwfCommit.V19NPGraphPreparation.place (leaf[s]) k *
        V19NPGraphPreparation.recordedKraus L₀ s k) * C₀ false i)
    rw [Matrix.mul_assoc]
    exact rows_place (leaf[s]) k (recorded_rows index m capacity positive s k i x y full cycle empty)

private theorem fallback_kraus_rows (c : OwfCommit.V19NPGraphPreparation.Choice L₀) (i : Fin size)
    {G : GraphInstance} {π : Relabeling G.vertices} {s : Edge G.vertices → Bits (P.senderCoins n)}
    {r : Edge G.vertices → Bits (P.receiverCoins n)} (fallback : (index i).val = .fallback G π s r) :
    ∃ b, Rows (L₀).test.bit b
      (V19NPGraphPreparation.kraus L₀ c * V19NPResponsePreparation.fullColumns S₀ i) := by
  obtain ⟨b,h⟩ := branch_rows index m capacity positive c i fallback
  refine ⟨b,?_⟩
  simp only [V19NPGraphPreparation.kraus,Matrix.smul_mul,Matrix.mul_assoc]
  exact rows_scale (rows_place branches c.1 h) _

/-- Each Kraus branch of an actual honest fallback path has zero entries
between distinct opening bits, even for an arbitrary input operator. -/
theorem fallback (c : OwfCommit.V19NPGraphPreparation.Choice L₀) (i : Fin size)
    {G : GraphInstance} {π : Relabeling G.vertices} {s : Edge G.vertices → Bits (P.senderCoins n)}
    {r : Edge G.vertices → Bits (P.receiverCoins n)} (honest : (index i).val = .fallback G π s r)
    (ρ : Operator (Res₀ false i).dim) (u v : Fin (L₀).test.dim) (different : (L₀).test.bit u ≠ (L₀).test.bit v) :
    let B := V19NPGraphPreparation.kraus L₀ c * V19NPResponsePreparation.fullColumns S₀ i
    (B * ρ * Bᴴ) u v = 0 := by
  obtain ⟨b,h⟩ := fallback_kraus_rows index m capacity positive c i honest
  exact rows_path h ρ u v different

/-- The corresponding assertion holds with the edge selected externally. -/
theorem atEdge_fallback (s : Fin m) (c : Fin (V19NPGraphPreparation.atEdge L₀ s).rank) (i : Fin size)
    {G : GraphInstance} {π : Relabeling G.vertices} {a : Edge G.vertices → Bits (P.senderCoins n)}
    {r : Edge G.vertices → Bits (P.receiverCoins n)} (honest : (index i).val = .fallback G π a r)
    (ρ : Operator (Res₀ false i).dim) (u v : Fin (L₀).test.dim) (different : (L₀).test.bit u ≠ (L₀).test.bit v) :
    let B := (V19NPGraphPreparation.atEdge L₀ s).kraus c * V19NPResponsePreparation.fullColumns S₀ i
    (B * ρ * Bᴴ) u v = 0 := by
  let j := (Fintype.equivFin (OwfCommit.V19NPGraphPreparation.EdgeChoice L₀ s)).symm c
  obtain ⟨b,h⟩ := branch_rows index m capacity positive ⟨(j.1,s),j.2⟩ i honest
  apply rows_path (b := b) _ ρ u v different
  change Rows (L₀).test.bit b
    (OwfCommit.V19NPGraphPreparation.edgeKraus L₀ s j * C₀ false i)
  simp only [OwfCommit.V19NPGraphPreparation.edgeKraus,Matrix.smul_mul,Matrix.mul_assoc]
  exact rows_scale (rows_place branches (j.1,s) h) _

/-- Summing over the retained arms and outcomes preserves zero cross-bit entries. -/
theorem atEdge_apply_fallback (s : Fin m) (i : Fin size)
    {G : GraphInstance} {π : Relabeling G.vertices} {a : Edge G.vertices → Bits (P.senderCoins n)}
    {r : Edge G.vertices → Bits (P.receiverCoins n)} (honest : (index i).val = .fallback G π a r)
    (ρ : Operator (Res₀ false i).dim) (u v : Fin (L₀).test.dim) (different : (L₀).test.bit u ≠ (L₀).test.bit v) :
    let F := V19NPResponsePreparation.fullColumns S₀ i
    ((V19NPGraphPreparation.atEdge L₀ s).apply (F * ρ * Fᴴ)) u v = 0 := by
  dsimp only
  rw [V19NPOpeningAttack.Preparation.apply, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro c _
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    atEdge_fallback index m capacity positive s c i honest ρ u v different

/-- The posterior preparation used on the selected wire has the same
zero cross-bit entries on the honest fallback. -/
theorem atEdge_local_fallback (s : Fin m) (i : Fin size)
    {G : GraphInstance} {π : Relabeling G.vertices} {a : Edge G.vertices → Bits (P.senderCoins n)}
    {r : Edge G.vertices → Bits (P.receiverCoins n)} (honest : (index i).val = .fallback G π a r)
    (ρ : Operator (Res₀ false i).dim) (u v : Fin (L₀).test.dim) (different : (L₀).test.bit u ≠ (L₀).test.bit v) :
    ((V19NPResponsePreparation.localPreparation (V19NPGraphPreparation.atEdge L₀ s) S₀ i).apply ρ) u v = 0 := by
  rw [V19NPResponsePreparation.localPreparation,V19NPResponsePreparation.afterIsometry_apply]
  exact atEdge_apply_fallback index m capacity positive s i honest ρ u v different

end Fallback

section Abort

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {base : BitProtocol} {n size : ℕ} (valid : PublicStop.Rule)
  (index : Fin size ≃ (before U D A (valid.protocol base) n).support) (m : ℕ)
  (capacity : V19NPResponseRegisters.Capacity index m) (positive : 0 < m)

local notation "L₀" => V19NPResponseRegisters.length index m capacity positive
local notation "S₀" => NativeResponseSectors.sectors index m

/-- An actual abort path gives zero before an opening challenge is issued. -/
theorem abort (c : V19NPScreenedFactors.Choice L₀) (i : Fin size) {G : GraphInstance}
    (failed : (index i).val = .abort G) :
    V19NPGraphPreparation.kraus L₀ c * V19NPResponsePreparation.fullColumns S₀ i = 0 := by
  apply V19NPScreenedFactors.kraus_fullColumns_zero valid index m capacity positive
  rw [failed]
  rfl

/-- The fixed edge preparation also annihilates every column of an actual abort. -/
theorem atEdge_abort (s : Fin m) (c : Fin (V19NPGraphPreparation.atEdge L₀ s).rank) (i : Fin size)
    {G : GraphInstance} (failed : (index i).val = .abort G) :
    (V19NPGraphPreparation.atEdge L₀ s).kraus c * V19NPResponsePreparation.fullColumns S₀ i = 0 := by
  apply V19NPScreenedFactors.atEdge_kraus_fullColumns_zero valid index m capacity positive
  rw [failed]
  rfl

end Abort
end
end OwfCommit.V19NPFallbackGap
