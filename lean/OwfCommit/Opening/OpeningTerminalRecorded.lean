import OwfCommit.Opening.OpeningTerminalCoherent

/-! The recorded arm reads the complete edge-bit pattern from the full
reply and uses the physical rotation for its retained two-arm test. -/
namespace OwfCommit.OpeningTerminalRecorded

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix ProverInstruments
open EdgeDephasing ProverResponseLaw RecordedConflict ResponseMeasurement SimulatorCost NPLocalResponse SharedOpeningProgram
open OpeningCommonLayoutCore
open OpeningCommonLayoutSemantic (coreDim coreColumns reachedEmbedding)
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2000

open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NPLocalResponse.adjoint_intertwines from OwfCommit.Arguments.Provers.LocalResponse
open private OwfCommit.NPLocalOpening.decodeFull OwfCommit.NPLocalOpening.localCycle
  OwfCommit.NPLocalOpening.programScore OwfCommit.NPLocalOpening.control_preparation
  OwfCommit.NPLocalOpening.control_scores OwfCommit.NPLocalOpening.controlEmbedding from OwfCommit.Arguments.Provers.LocalOpening

noncomputable section

local notation "push" => CHVBranchTransport.embed
local notation "E[" e "]" => ProverResponseLaw.insert e

private def restrictUnitary {w d : ℕ} (J : Fin d ↪ Fin w)
    (V : Matrix.unitaryGroup (Fin w) ℂ) (C : Operator d)
    (initializedColumns : V.val * E[J] = E[J] * C) : Matrix.unitaryGroup (Fin d) ℂ := by
  refine ⟨C,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose]
  calc
    Cᴴ * C = (E[J] * C)ᴴ * (E[J] * C) := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc E[J]ᴴ,
        OwfCommit.NativeResponseSectors.insert_gram,Matrix.one_mul]
    _ = 1 := by
      rw [← initializedColumns,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V.valᴴ,
        show V.valᴴ * V.val = 1 from Unitary.coe_star_mul_self V,Matrix.one_mul,
        OwfCommit.NativeResponseSectors.insert_gram]

section History

set_option allowUnsafeReducibility true in
attribute [local reducible] NPGenerator.install SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

variable {R : Relation} (A : Program R) (P : BitProtocol) (n p : ℕ)
  (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) (c : Message) (ρ : State (2^p))

local notation "Fam" => NPGenerator.install (uniformFamily R) uniformGenerators
local notation "history" => (Prepared.live x G j t ⟨2^p,c,ρ⟩ : Prepared ((Fam).machines.Memory A n) P n)
local notation "W" => adaptiveAnswers A n p x G j t c
local notation "fit" => adaptiveFit A n p x G j t c
local notation "phys" => placement W fit
local notation "sem" => reachedEmbedding A P n x G j t c ρ
local notation "q" => OpeningCommonLayout.width p (adaptiveEnv A n p x G j t c)
local notation "Q" => 2^q
local notation "L[" m "," b "]" => OpeningTerminalDecode.layout A n p x G j t c m b
local notation "R[" m "," b "]" => responseLayout history m b
local notation "physWord" => OpeningTerminalDecode.word A n p x G j t c
local notation "physRotation" => MeasuredGateError.wordUnitary (rotationWord A n p x G j t c)

attribute [local irreducible] OpeningCommonLayout.word SharedOpeningProgram.adaptivePhysical

private def cycle (a : Fin Q) : CycleResponse G.vertices :=
  cycleFromWire G.vertices (physWord true 0 a)

/-- The opening bit and witness are decoded at the actual physical
address. The full and cycle sectors use their original observer reports. -/
def program (edge : Edge G.vertices) : ControlProgram P n where
  dim := Q
  transcript := t edge
  bit a := decide (edge ∈ (cycle A n p x G j t c a).cycle)
  witness a := if h : edge ∈ (cycle A n p x G j t c a).cycle then
      (cycle A n p x G j t c a).witness ⟨edge,h⟩
    else (OwfCommit.NPLocalOpening.decodeFull G.vertices (physWord false 0 a)).witness edge
  origin := false
  U := physRotation

def keep {d m : ℕ} (L : Layout d m) (pattern : Fin m → Bool) (a : Fin d) : Bool :=
  L.flag P n false a && decide ((fun s => L.full.labels.measuredBit s a) = pattern)

theorem keep_common {m : ℕ} (pattern : Fin m → Bool) (i : Fin (coreDim W)) :
    keep P n L[m,false] pattern (phys i) = keep P n R[m,false] pattern (sem i) := by
  have labels : (fun s => L[m,false].full.labels.measuredBit s (phys i)) =
      (fun s => R[m,false].full.labels.measuredBit s (sem i)) :=
    funext fun s => OpeningTerminalCoherent.bit_common A P n p x G j t c ρ s i
  simp only [keep,OpeningTerminalCoherent.flag_common A P n p x G j t c ρ false i,labels]

private def coreRotation : Matrix.unitaryGroup (Fin (coreDim W)) ℂ :=
  @restrictUnitary Q (coreDim W) phys physRotation (OpeningTerminalCoherent.rotate A n p x G j t c)
    (OpeningTerminalCoherent.physical_rotation A n p x G j t c)

private def coreProgram (edge : Edge G.vertices) : ControlProgram P n where
  dim := coreDim W
  transcript := t edge
  bit a := (program A P n p x G j t c edge).bit (phys a)
  witness a := (program A P n p x G j t c edge).witness (phys a)
  origin := false
  U := coreRotation A n p x G j t c

set_option allowUnsafeReducibility true in
attribute [local reducible] program coreProgram NPLocalOpening.recordedProgram

private theorem cycle_common (i : Fin (coreDim W)) :
    cycle A n p x G j t c (phys i) = OwfCommit.NPLocalOpening.localCycle history (sem i) :=
  congrArg (cycleFromWire G.vertices) (OpeningTerminalDecode.word_common A P n p x G j t c ρ true i)

private theorem labels_common (edge : Edge G.vertices) (i : Fin (coreDim W)) :
    (program A P n p x G j t c edge).bit (phys i) =
        (NPLocalOpening.recordedProgram history edge).bit (sem i) ∧
      (program A P n p x G j t c edge).witness (phys i) =
        (NPLocalOpening.recordedProgram history edge).witness (sem i) := by
  let label (C : CycleResponse G.vertices) (full : Message) :=
    (decide (edge ∈ C.cycle), if h : edge ∈ C.cycle then C.witness ⟨edge,h⟩
      else (OwfCommit.NPLocalOpening.decodeFull G.vertices full).witness edge)
  have row := congrArg₂ label (cycle_common A P n p x G j t c ρ i)
    (OpeningTerminalDecode.word_common A P n p x G j t c ρ false i)
  exact ⟨congrArg Prod.fst row,congrArg Prod.snd row⟩

/-- Preparation from the native full answer and one complete pattern of
its measured edge bits. The two rails retain their relative amplitude. -/
def columns {m : ℕ} (edge : Edge G.vertices) (pattern : Fin m → Bool) :
    Matrix (Fin (program A P n p x G j t c edge).controlDim) (Fin (2^p)) ℂ :=
  Real.sqrt (1/2) • ((program A P n p x G j t c edge).preparation *
    (selectionProjector (keep P n L[m,false] pattern) *
      (run (OpeningCommonLayout.word W fit false) *
        E[OpeningCommonLayout.inputCoord p (adaptiveEnv A n p x G j t c)])))

def score {m : ℕ} (edge : Edge G.vertices) (pattern : Fin m → Bool) (measure : Bool) (σ : Operator (2^p)) : ℝ :=
  OwfCommit.NPLocalOpening.programScore (program A P n p x G j t c edge) measure
    (push (columns A P n p x G j t c edge pattern) σ)

private theorem lift_preparation (V B : ControlProgram P n) (J : Fin B.dim ↪ Fin V.dim)
    (agree : V.U.val * E[J] = E[J] * B.U.val)
    {d : ℕ} (C : Matrix (Fin V.dim) (Fin d) ℂ) (X : Matrix (Fin B.dim) (Fin d) ℂ)
    (input : C = E[J] * X) :
    Real.sqrt (1/2) • (V.preparation * C) =
      E[OwfCommit.NPLocalOpening.controlEmbedding J] * (Real.sqrt (1/2) • (B.preparation * X)) := by
  rw [input,← Matrix.mul_assoc,OwfCommit.NPLocalOpening.control_preparation V B J agree,
    Matrix.mul_assoc,Matrix.mul_smul]

theorem score_eq {m : ℕ} (edge : Edge G.vertices) (pattern : Fin m → Bool)
    (measure : Bool) (σ : Operator (2^p)) :
    score A P n p x G j t c edge pattern measure σ =
      NPLocalOpening.recordedScore history edge pattern measure σ := by
  let Gp := program A P n p x G j t c edge
  let Gs := NPLocalOpening.recordedProgram history edge
  let C := coreProgram A P n p x G j t c edge
  let coreKeep i := keep P n R[m,false] pattern (sem i)
  let X : Matrix (Fin C.dim) (Fin (2^p)) ℂ := selectionProjector coreKeep * coreColumns W false
  let Y := Real.sqrt (1/2) • (C.preparation * X)
  have fwdP : Gp.U.val * E[phys] = E[phys] * C.U.val :=
    OpeningTerminalCoherent.physical_rotation A n p x G j t c
  have fwdS : Gs.U.val * E[sem] = E[sem] * C.U.val :=
    OpeningTerminalCoherent.semantic_rotation A P n p x G j t c ρ
  have semFull : recordedFilter history pattern * responseColumns history false = E[sem] * X :=
    OpeningTerminalCoherent.filter_columns sem (keep P n R[m,false] pattern) coreKeep (fun _ => rfl)
      (responseColumns history false) (coreColumns W false)
      (OpeningCommonLayoutSemantic.reachedColumns A P n x G j t c ρ false).symm
  have physFull : selectionProjector (keep P n L[m,false] pattern) *
      (run (OpeningCommonLayout.word W fit false) *
        E[OpeningCommonLayout.inputCoord p (adaptiveEnv A n p x G j t c)]) = E[phys] * X :=
    OpeningTerminalCoherent.filter_columns phys (keep P n L[m,false] pattern) coreKeep
      (keep_common A P n p x G j t c ρ pattern) _ (coreColumns W false)
      (OpeningTerminalCoherent.full_columns A n p x G j t c)
  have semCol : NPLocalOpening.recordedColumns history edge pattern =
      E[OwfCommit.NPLocalOpening.controlEmbedding sem] * Y :=
    lift_preparation P n Gs C sem fwdS _ X semFull
  have physCol : columns A P n p x G j t c edge pattern =
      E[OwfCommit.NPLocalOpening.controlEmbedding phys] * Y :=
    lift_preparation P n Gp C phys fwdP _ X physFull
  let JP := E[OwfCommit.NPLocalOpening.controlEmbedding phys]
  let JS := E[OwfCommit.NPLocalOpening.controlEmbedding sem]
  have hPhys := (congrArg (fun M : Matrix (Fin Gp.controlDim) (Fin (2^p)) ℂ => push M σ) physCol).trans
    (CHVBranchTransport.embed_embed JP Y σ).symm
  have hSem := (congrArg (fun M : Matrix (Fin Gs.controlDim) (Fin (2^p)) ℂ => push M σ) semCol).trans
    (CHVBranchTransport.embed_embed JS Y σ).symm
  have physical := OwfCommit.NPLocalOpening.control_scores Gp C phys fwdP
    (OwfCommit.NPLocalResponse.adjoint_intertwines E[phys] Gp.U C.U fwdP) rfl
    (fun _ => rfl) (fun _ => rfl) measure (push Y σ)
  have semantic := OwfCommit.NPLocalOpening.control_scores Gs C sem fwdS
      (OwfCommit.NPLocalResponse.adjoint_intertwines E[sem] Gs.U C.U fwdS) rfl
      (fun i => (labels_common A P n p x G j t c ρ edge i).1.symm)
      (fun i => (labels_common A P n p x G j t c ρ edge i).2.symm) measure (push Y σ)
  exact (congrArg (OwfCommit.NPLocalOpening.programScore Gp measure) hPhys).trans
    (physical.trans (semantic.symm.trans (congrArg (OwfCommit.NPLocalOpening.programScore Gs measure) hSem.symm)))

end History
end
end OwfCommit.OpeningTerminalRecorded
