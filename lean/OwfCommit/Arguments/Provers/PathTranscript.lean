import OwfCommit.Arguments.Provers.ScreenedFactors
import OwfCommit.Arguments.Provers.LiveDensity

/-! Each physical opening row on a selected graph path carries the
transcript of that path's actual edge. -/
namespace OwfCommit.NPPathTranscript

open Matrix HamiltonianProtocol EdgeDephasing ResponseMeasurement ProverResponseLaw
open ProverInstruments ArgumentReduction CircuitSoundness RecordedConflict
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 1600

set_option allowUnsafeReducibility true in
attribute [local reducible] NPResponseRegisters.length NativeResponseSectors.sectors

open private OwfCommit.NPGraphPreparation.branchKraus OwfCommit.NPGraphPreparation.branchRank
  OwfCommit.NPGraphPreparation.recordProjector OwfCommit.NPGraphPreparation.keyMatch
  OwfCommit.NPGraphPreparation.edgeKraus OwfCommit.NPGraphPreparation.EdgeChoice
  OwfCommit.NPGraphPreparation.place from OwfCommit.Arguments.Provers.GraphPreparation
open private OwfCommit.NativeResponseSectors.tag OwfCommit.NativeResponseSectors.tag_output from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.OpeningMixture.coords OwfCommit.OpeningMixture.branch from OwfCommit.Opening.OpeningMixture
open private OwfCommit.HeavyOpeningMap.inject from OwfCommit.Recording.HeavySources.OpeningMap
open private OwfCommit.CircuitSoundness.Length.controlledTest from OwfCommit.Arguments.Soundness.CircuitSoundness
open private OwfCommit.NPScreenedFactors.select_insert_zero from OwfCommit.Arguments.Provers.ScreenedFactors
open private OwfCommit.NPResponseRegisters.chosenEdge OwfCommit.NPResponseRegisters.programFor
  from OwfCommit.Arguments.Provers.ResponseRegisters
open private OwfCommit.NPOpeningAttack.Preparation.select from OwfCommit.Arguments.Provers.OpeningAttack

private theorem place_live {I : Type} [Fintype I] {d : ℕ} (tests : I → OpeningTest) (i : I)
    (A : Matrix (Fin (tests i).dim) (Fin d) ℂ)
    (row : Fin (Fintype.card (Σ j, Fin (tests j).dim))) (col : Fin d)
    (live : (OwfCommit.NPGraphPreparation.place tests i * A) row col ≠ 0) :
    ∃ x : Fin (tests i).dim, OwfCommit.OpeningMixture.coords tests row = ⟨i,x⟩ ∧ A x col ≠ 0 := by
  let axes := OwfCommit.OpeningMixture.coords tests
  obtain ⟨⟨j,x⟩,rfl⟩ := axes.symm.surjective row
  by_cases hit : j = i
  · subst j
    refine ⟨x,axes.apply_symm_apply _,?_⟩
    simpa [OwfCommit.NPGraphPreparation.place,OwfCommit.HeavyOpeningMap.inject,
      axes,Matrix.mul_apply,ite_mul] using live
  · exact (live (by simp [OwfCommit.NPGraphPreparation.place,OwfCommit.HeavyOpeningMap.inject,
      axes,Matrix.mul_apply,hit])).elim

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {P : BitProtocol} {n size : ℕ}
  (index : Fin size ≃ (before U D A P n).support) (m : ℕ)
  (capacity : NPResponseRegisters.Capacity index m) (positive : 0 < m)

local notation "Q₀" => (NativeResponseSectors.round index m)
local notation "S₀" => (NativeResponseSectors.sectors index m)
local notation "L₀" => (NPResponseRegisters.length index m capacity positive)
local notation "out₀" => fun i => component ((NativeResponseSectors.sectors index m).output false) i
local notation "Response₀" => fun i => response U A P n false (index i).val
local notation "recKey" => (NPResponseRegisters.length index m capacity positive).registers.blocks.publicIndex
local notation "columns" => NPResponsePreparation.fullColumns (NativeResponseSectors.sectors index m)
local notation "branches" => OwfCommit.OpeningMixture.branch (NativeResponseSectors.round index m).accepted.coherent
  (NPResponseRegisters.length index m capacity positive).recordedTest

private theorem coherent_live (s : Fin m) (i : Fin size) (past : Fin s.val → Bool)
    (row : Fin (L₀).dim) (col : Fin (Response₀ i).dim)
    (live : (NPGraphPreparation.coherentKraus Q₀ s past * columns i) row col ≠ 0) :
    ∃ j, row = out₀ i j := by
  by_contra absent
  have off (a : Fin (Response₀ i).outDim) : row ≠ out₀ i a := fun h => absent ⟨a,h⟩
  have row_zero : columns i row col = 0 := by
    simp [NPResponsePreparation.fullColumns,ProverResponseLaw.insert,Matrix.mul_apply,off]
  exact live (by simp [NPGraphPreparation.coherentKraus,selectionProjector,Matrix.diagonal_mul,row_zero])

private theorem recorded_live_key (s : Fin m) (k : Fin ((L₀).publicRecords s).size) (i : Fin size)
    (row : Fin (OwfCommit.CircuitSoundness.Length.controlledTest L₀ s k).dim) (col : Fin (Response₀ i).dim)
    (live : (NPGraphPreparation.recordedKraus L₀ s k * columns i) row col ≠ 0) : (recKey k).1 = i := by
  by_contra different
  have project : OwfCommit.NPGraphPreparation.recordProjector L₀ (recKey k) *
      ProverResponseLaw.insert (out₀ i) = 0 := by
    unfold OwfCommit.NPGraphPreparation.recordProjector
    apply OwfCommit.NPScreenedFactors.select_insert_zero
    intro j
    have tag : (L₀).registers.blocks.key (out₀ i j) = i :=
      OwfCommit.NativeResponseSectors.tag_output index false i j
    have miss : OwfCommit.NPGraphPreparation.keyMatch L₀ (recKey k) (out₀ i j) = false := by
      change decide ((L₀).registers.blocks.key (out₀ i j) = (recKey k).1 ∧ _) = false
      exact decide_eq_false (fun matchKey => different (matchKey.1.symm.trans tag))
    simp only [miss,Bool.and_false]
  have kill : NPGraphPreparation.recordedKraus L₀ s k * ProverResponseLaw.insert (out₀ i) = 0 := by
    simp only [NPGraphPreparation.recordedKraus,Matrix.smul_mul,Matrix.mul_assoc,project,Matrix.mul_zero,smul_zero]
  exact live (by rw [NPResponsePreparation.fullColumns,← Matrix.mul_assoc,kill,Matrix.zero_mul]; rfl)

private theorem recorded_pattern (s : Fin m) (k : Fin ((L₀).publicRecords s).size)
    (row : Fin (OwfCommit.CircuitSoundness.Length.controlledTest L₀ s k).dim) : (recKey k).2 s = false := by
  cases pat : (recKey k).2 s
  · rfl
  · have empty : (NPResponseRegisters.program index m s (recKey k)).dim = 0 := by
      simp [NPResponseRegisters.program,OwfCommit.NPResponseRegisters.chosenEdge,
        OwfCommit.NPResponseRegisters.programFor,pat]
    have dim : (OwfCommit.CircuitSoundness.Length.controlledTest L₀ s k).dim = 0 := by
      change (NPResponseRegisters.program index m s (recKey k)).controlDim = 0
      simp [ControlProgram.controlDim,empty]
    exact (Fin.cast dim row).elim0

private theorem program_transcript (s : Fin m) (key : (L₀).registers.blocks.PublicKey)
    (i : Fin size) (edge : Edge (index i).val.graph.vertices)
    (hit : (edgeOrder (index i).val.graph.vertices)[s.val]? = some edge)
    (same : key.1 = i) (pat : key.2 s = false) :
    (NPResponseRegisters.program index m s key).transcript = (index i).val.transcripts edge := by
  rcases key with ⟨j,p⟩
  change j = i at same
  subst j
  exact NPResponseRegisters.program_real_zero index m s (i,p) edge hit pat

/-- A nonzero opening row is labelled by the actual selected edge's
transcript, for every hidden Kraus index and input column. -/
theorem kraus_fullColumns_transcript (s : Fin m) (i : Fin size)
    (edge : Edge (index i).val.graph.vertices) (hit : (edgeOrder (index i).val.graph.vertices)[s.val]? = some edge)
    (k : Fin (NPGraphPreparation.atEdge L₀ s).rank) (row : Fin (L₀).test.dim) (col : Fin (Response₀ i).dim)
    (live : ((NPGraphPreparation.atEdge L₀ s).kraus k * columns i) row col ≠ 0) :
    (L₀).test.transcript row = (index i).val.transcripts edge := by
  let c := (Fintype.equivFin (OwfCommit.NPGraphPreparation.EdgeChoice L₀ s)).symm k
  change (OwfCommit.NPGraphPreparation.edgeKraus L₀ s c * columns i) row col ≠ 0 at live
  rcases c with ⟨arm,a⟩
  have active : (OwfCommit.NPGraphPreparation.place branches (arm,s) *
      (OwfCommit.NPGraphPreparation.branchKraus L₀ (arm,s) a * columns i)) row col ≠ 0 := by
    intro zero
    apply live
    simp [OwfCommit.NPGraphPreparation.edgeKraus,Matrix.smul_mul,Matrix.mul_assoc,Matrix.smul_apply,zero]
  obtain ⟨x,coordinate,nonzero⟩ := place_live branches (arm,s) _ row col active
  have placed : (L₀).test.transcript row = (branches (arm,s)).transcript x :=
    congrArg (fun z : Σ i, Fin (branches i).dim => (branches z.1).transcript z.2) coordinate
  rw [placed]
  cases arm with
  | false =>
    change (NPGraphPreparation.coherentKraus Q₀ s ((Fintype.equivFin _).symm a) * columns i) x col ≠ 0 at nonzero
    obtain ⟨j,hx⟩ := coherent_live index m capacity positive s i _ x col nonzero
    change (Q₀).accepted.labels.transcript s x = _
    rw [hx]
    let transcriptAt (i' : Fin size) :=
      (((edgeOrder (index i').val.graph.vertices)[s.val]?).map (index i').val.transcripts).getD []
    change transcriptAt (OwfCommit.NativeResponseSectors.tag index (out₀ i j)) = _
    have tag : OwfCommit.NativeResponseSectors.tag index (out₀ i j) = i :=
      OwfCommit.NativeResponseSectors.tag_output index false i j
    exact (congrArg transcriptAt tag).trans (by simp [transcriptAt,hit])
  | true =>
    let leaf := OwfCommit.CircuitSoundness.Length.controlledTest L₀ s
    change ((OwfCommit.NPGraphPreparation.place leaf a * NPGraphPreparation.recordedKraus L₀ s a) *
      columns i) x col ≠ 0 at nonzero
    rw [Matrix.mul_assoc] at nonzero
    obtain ⟨y,coordinate',nonzero'⟩ := place_live leaf a _ x col nonzero
    have placed' : (branches (true,s)).transcript x = (leaf a).transcript y :=
      congrArg (fun z : Σ b, Fin (leaf b).dim => (leaf z.1).transcript z.2) coordinate'
    rw [placed']
    change (NPResponseRegisters.program index m s (recKey a)).transcript = _
    exact program_transcript index m capacity positive s (recKey a) i edge hit
      (recorded_live_key index m capacity positive s a i y col nonzero')
      (recorded_pattern index m capacity positive s a y)

/-- The transcript guard preserves the full Kraus map from the
original prover register on this path. -/
theorem restrict_kraus_fullColumns (s : Fin m) (i : Fin size)
    (edge : Edge (index i).val.graph.vertices) (hit : (edgeOrder (index i).val.graph.vertices)[s.val]? = some edge)
    (k : Fin (NPGraphPreparation.atEdge L₀ s).rank) :
    (((NPGraphPreparation.atEdge L₀ s).restrict (fun row => (L₀).test.transcript row = (index i).val.transcripts edge)).kraus k *
      columns i) = (NPGraphPreparation.atEdge L₀ s).kraus k * columns i := by
  change ((OwfCommit.NPOpeningAttack.Preparation.select (fun row => (L₀).test.transcript row = (index i).val.transcripts edge) *
    (NPGraphPreparation.atEdge L₀ s).kraus k) * columns i) = _
  rw [Matrix.mul_assoc]
  ext row col : 1
  rw [OwfCommit.NPOpeningAttack.Preparation.select,Matrix.diagonal_mul]
  by_cases h : (L₀).test.transcript row = (index i).val.transcripts edge
  · simp [h]
  · have zero : ((NPGraphPreparation.atEdge L₀ s).kraus k * columns i) row col = 0 := by
      by_contra bad
      exact h (kraus_fullColumns_transcript index m capacity positive s i edge hit k row col bad)
    simp [zero]

/-- The actual transcript guard has no effect on this path's output,
including on all coherent off-diagonal entries. -/
theorem guard_preserves_apply (s : Fin m) (i : Fin size)
    (edge : Edge (index i).val.graph.vertices) (hit : (edgeOrder (index i).val.graph.vertices)[s.val]? = some edge)
    (ρ : Operator (Response₀ i).dim) :
    ((NPGraphPreparation.atEdge L₀ s).restrict (fun row => (L₀).test.transcript row = (index i).val.transcripts edge)).apply
      (columns i * ρ * (columns i)ᴴ) =
        (NPGraphPreparation.atEdge L₀ s).apply (columns i * ρ * (columns i)ᴴ) := by
  let K := NPGraphPreparation.atEdge L₀ s
  let next := K.restrict (fun row => (L₀).test.transcript row = (index i).val.transcripts edge)
  change (∑ k : Fin K.rank, next.kraus k * (columns i * ρ * (columns i)ᴴ) * (next.kraus k)ᴴ) =
    ∑ k : Fin K.rank, K.kraus k * (columns i * ρ * (columns i)ᴴ) * (K.kraus k)ᴴ
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (next.kraus k * columns i) * ρ * (next.kraus k * columns i)ᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (K.kraus k * columns i) * ρ * (K.kraus k * columns i)ᴴ := by
      rw [restrict_kraus_fullColumns index m capacity positive s i edge hit k]
    _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Restricting after precomposing with the native response isometry
also leaves the preparation unchanged on each input operator. -/
theorem guard_preserves_local_apply (s : Fin m) (i : Fin size)
    (edge : Edge (index i).val.graph.vertices) (hit : (edgeOrder (index i).val.graph.vertices)[s.val]? = some edge)
    (ρ : Operator (Response₀ i).dim) :
    ((NPResponsePreparation.localPreparation (NPGraphPreparation.atEdge L₀ s) S₀ i).restrict
      (fun row => (L₀).test.transcript row = (index i).val.transcripts edge)).apply ρ =
      (NPResponsePreparation.localPreparation (NPGraphPreparation.atEdge L₀ s) S₀ i).apply ρ := by
  unfold NPOpeningAttack.Preparation.apply
  apply Finset.sum_congr rfl
  intro k _
  have same :
      ((NPResponsePreparation.localPreparation (NPGraphPreparation.atEdge L₀ s) S₀ i).restrict
        (fun row => (L₀).test.transcript row = (index i).val.transcripts edge)).kraus k =
        (NPResponsePreparation.localPreparation (NPGraphPreparation.atEdge L₀ s) S₀ i).kraus k := by
    change _ * ((NPGraphPreparation.atEdge L₀ s).kraus k * columns i) = _
    rw [← Matrix.mul_assoc]
    exact restrict_kraus_fullColumns index m capacity positive s i edge hit k
  rw [same]

section Live

open private OwfCommit.NPLiveDensity.lookup OwfCommit.NPLiveDensity.lookup_index from OwfCommit.Arguments.Provers.LiveDensity

variable {base : BitProtocol} (valid : PublicStop.Rule)
  (index₁ : Fin size ≃ (before U D A (valid.protocol base) n).support) (m₁ : ℕ)
  (capacity₁ : NPResponseRegisters.Capacity index₁ m₁) (positive₁ : 0 < m₁)

local notation "Prepared₁" => Prepared (U.machines.Memory A n) (valid.protocol base) n
local notation "L₁" => (NPResponseRegisters.length index₁ m₁ capacity₁ positive₁)
local notation "lookup₁" => (OwfCommit.NPLiveDensity.lookup valid index₁ m₁ capacity₁ positive₁)

private theorem lookup_guard (s : Fin m₁) (p : Prepared₁)
    (supported : p ∈ (before U D A (valid.protocol base) n).support)
    (edge : Edge p.graph.vertices) (hit : (edgeOrder p.graph.vertices)[s.val]? = some edge)
    (ρ : Operator p.quantum.1) :
    ((lookup₁ s p).restrict (fun row => (L₁).test.transcript row = p.transcripts edge)).apply ρ =
      (lookup₁ s p).apply ρ := by
  let i := index₁.symm ⟨p,supported⟩
  have same : (index₁ i).val = p := congrArg Subtype.val (index₁.apply_symm_apply ⟨p,supported⟩)
  revert edge hit ρ
  rw [← same]
  intro edge hit ρ
  rw [OwfCommit.NPLiveDensity.lookup_index valid index₁ m₁ capacity₁ positive₁ s i]
  exact guard_preserves_local_apply index₁ m₁ capacity₁ positive₁ s i edge hit ρ

/-- The external guard uses the transcript of the real fixed edge.
Outside the native support the finish is the rejecting preparation. -/
theorem finish_guard (s : Fin m₁) (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d : ℕ} (c : U.Control A n) (σ : State d) (edge : Edge G.vertices)
    (hit : (edgeOrder G.vertices)[s.val]? = some edge) :
    ((NPLiveDensity.finish valid index₁ m₁ capacity₁ positive₁ s x G j t c σ).restrict
      (fun row => (L₁).test.transcript row = t edge)).apply σ.density =
        (NPLiveDensity.finish valid index₁ m₁ capacity₁ positive₁ s x G j t c σ).apply σ.density := by
  let p : Prepared₁ := .live x G j t ⟨d,c,σ⟩
  by_cases supported : p ∈ (before U D A (valid.protocol base) n).support
  · exact lookup_guard valid index₁ m₁ capacity₁ positive₁ s p supported edge hit σ.density
  · rw [NPLiveDensity.finish_outside valid index₁ m₁ capacity₁ positive₁ s x G j t c σ supported]
    simp [NPAdaptiveFinish.reject,NPOpeningAttack.Preparation.restrict,NPOpeningAttack.Preparation.apply]

end Live

end
end OwfCommit.NPPathTranscript
