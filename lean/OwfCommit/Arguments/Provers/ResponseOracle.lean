import OwfCommit.Arguments.Provers.LocalResponse
import OwfCommit.Binding.ResponseReflection

/-! The local response reflection uses a coherent response call,
an exchange of initialized columns, and the inverse call. -/
namespace OwfCommit.NPResponseOracle

open Matrix HamiltonianProtocol ProverInstruments ProverResponseLaw ArgumentReduction
open NPLocalResponse
open scoped Classical ComplexOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

open private OwfCommit.NativeResponseSectors.insert_gram OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry OwfCommit.NativeResponseSectors.insert_mul_outside
  from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open private OwfCommit.RewindCircuit.zeroEmbedding from OwfCommit.Simulation.RewindCircuit

private def left (d e : ℕ) : Fin d ↪ Fin (d + e) :=
  ⟨fun a => finSumFinEquiv (.inl a), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩

private def right (d e : ℕ) : Fin e ↪ Fin (d + e) :=
  ⟨fun a => finSumFinEquiv (.inr a), fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)⟩

/-- Apply the two gates on their disjoint coordinate sectors of a sum. -/
def directSum {d e : ℕ} (G : Matrix.unitaryGroup (Fin d) ℂ)
    (H : Matrix.unitaryGroup (Fin e) ℂ) : Matrix.unitaryGroup (Fin (d + e)) ℂ := by
  let U := Matrix.fromBlocks G.val 0 0 H.val
  let f : Fin d ⊕ Fin e ≃ Fin (d + e) := finSumFinEquiv
  refine ⟨U.submatrix f.symm f.symm, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have gram : Uᴴ * U = 1 := by
    simp only [U,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,
      show G.valᴴ * G.val = 1 from Unitary.coe_star_mul_self G,
      show H.valᴴ * H.val = 1 from Unitary.coe_star_mul_self H,Matrix.fromBlocks_one]
  rw [gram,Matrix.submatrix_one_equiv]

private theorem directSum_left {d e : ℕ} (G : Matrix.unitaryGroup (Fin d) ℂ)
    (H : Matrix.unitaryGroup (Fin e) ℂ) :
    (directSum G H).val * ProverResponseLaw.insert (left d e) =
      ProverResponseLaw.insert (left d e) * G.val := by
  ext a j : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin d ⊕ Fin e ≃ Fin (d + e)).surjective a
  change Matrix.fromBlocks G.val 0 0 H.val (finSumFinEquiv.symm (finSumFinEquiv x))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases x with
  | inl k =>
      rw [Matrix.fromBlocks_apply₁₁]
      exact (OwfCommit.NativeResponseSectors.insert_mul_entry G.val (left d e) k j).symm
  | inr k =>
      rw [Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
      symm
      apply OwfCommit.NativeResponseSectors.insert_mul_outside
      rintro ⟨l,h⟩
      cases finSumFinEquiv.injective h

private theorem directSum_right {d e : ℕ} (G : Matrix.unitaryGroup (Fin d) ℂ)
    (H : Matrix.unitaryGroup (Fin e) ℂ) :
    (directSum G H).val * ProverResponseLaw.insert (right d e) =
      ProverResponseLaw.insert (right d e) * H.val := by
  ext a j : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin d ⊕ Fin e ≃ Fin (d + e)).surjective a
  change Matrix.fromBlocks G.val 0 0 H.val (finSumFinEquiv.symm (finSumFinEquiv x))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases x with
  | inl k =>
      rw [Matrix.fromBlocks_apply₁₂,Matrix.zero_apply]
      symm
      apply OwfCommit.NativeResponseSectors.insert_mul_outside
      rintro ⟨l,h⟩
      cases finSumFinEquiv.injective h
  | inr k =>
      rw [Matrix.fromBlocks_apply₂₂]
      exact (OwfCommit.NativeResponseSectors.insert_mul_entry H.val (right d e) k j).symm

variable {R : Relation} {U : Family R} {A : U.Program} {P : BitProtocol} {n : ℕ}
  (p : Prepared (U.machines.Memory A n) P n) (b : Bool)

local notation "N" => response U A P n b p
local notation "J" => ProverResponseLaw.insert (initCoord p)

/-- The blank record in the ordinary response output sector. -/
def blankCoord : Fin p.quantum.1 ↪ Fin (workDim p) :=
  (⟨fun j => InstrumentDilation.coordinate (N).action.instrument (j,none),
    fun _ _ h => congrArg Prod.fst ((InstrumentDilation.coordinate (N).action.instrument).injective h)⟩ :
    Fin p.quantum.1 ↪ Fin (N).outDim).trans (outCoord p b)

local notation "B" => ProverResponseLaw.insert (blankCoord p b)

theorem blankColumns :
    B = ProverResponseLaw.insert (outCoord p b) *
      OwfCommit.RewindCircuit.zeroEmbedding (N).dim (InstrumentDilation.blank (N).action.instrument) := by
  let f : Fin p.quantum.1 ↪ Fin (N).outDim :=
    ⟨fun j => InstrumentDilation.coordinate (N).action.instrument (j,none),
      fun _ _ h => congrArg Prod.fst ((InstrumentDilation.coordinate (N).action.instrument).injective h)⟩
  have h : ProverResponseLaw.insert f =
      OwfCommit.RewindCircuit.zeroEmbedding (N).dim (InstrumentDilation.blank (N).action.instrument) := rfl
  rw [← h,OwfCommit.NPLocalResponse.insert_comp]
  rfl

private theorem input_blank_disjoint : Jᴴ * B = 0 := by
  apply ResponseReflection.disjoint
  cases b <;> intro i j h <;> simp [initCoord,blankCoord,outCoord] at h
  all_goals
    have values := congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at values
    omega

/-- Exchange each input basis column with its blank record column. -/
def blankSwap : Matrix.unitaryGroup (Fin (workDim p)) ℂ :=
  ResponseReflection.gate J B (OwfCommit.NativeResponseSectors.insert_gram _)
    (OwfCommit.NativeResponseSectors.insert_gram _) (input_blank_disjoint p b)

theorem blankSwap_input : (blankSwap p b).val * J = B :=
  ResponseReflection.initialized _ _ (OwfCommit.NativeResponseSectors.insert_gram _)
    (input_blank_disjoint p b)

theorem blankSwap_blank : (blankSwap p b).val * B = J :=
  ResponseReflection.undo _ _ (OwfCommit.NativeResponseSectors.insert_gram _)
    (input_blank_disjoint p b)

theorem blankSwap_fixed {v : ℕ} (X : Matrix (Fin (workDim p)) (Fin v) ℂ)
    (input : Jᴴ * X = 0) (blank : Bᴴ * X = 0) : (blankSwap p b).val * X = X :=
  ResponseReflection.fixed _ _ X input blank

/-- Extend a coherent response call by the identity on the input sector
and on the other challenge's output sector. -/
def extendedCall (D : Matrix.unitaryGroup (Fin (N).outDim) ℂ) :
    Matrix.unitaryGroup (Fin (workDim p)) ℂ := by
  cases b
  · exact directSum 1 (directSum D 1)
  · exact directSum 1 (directSum 1 D)

theorem extendedCall_input (D : Matrix.unitaryGroup (Fin (N).outDim) ℂ) :
    (extendedCall p b D).val * J = J := by
  let d := p.quantum.1
  let e := (response U A P n false p).outDim
  let f := (response U A P n true p).outDim
  cases b
  · change (directSum (1 : Matrix.unitaryGroup (Fin d) ℂ)
      (directSum D (1 : Matrix.unitaryGroup (Fin f) ℂ))).val * ProverResponseLaw.insert (left d (e + f)) = J
    rw [directSum_left]
    exact Matrix.mul_one _
  · change (directSum (1 : Matrix.unitaryGroup (Fin d) ℂ)
      (directSum (1 : Matrix.unitaryGroup (Fin e) ℂ) D)).val * ProverResponseLaw.insert (left d (e + f)) = J
    rw [directSum_left]
    exact Matrix.mul_one _

theorem extendedCall_output (D : Matrix.unitaryGroup (Fin (N).outDim) ℂ) :
    (extendedCall p b D).val * ProverResponseLaw.insert (outCoord p b) =
      ProverResponseLaw.insert (outCoord p b) * D.val := by
  cases b
  · let d := p.quantum.1
    let e := (response U A P n false p).outDim
    let f := (response U A P n true p).outDim
    have fact : ProverResponseLaw.insert (outCoord p false) =
        ProverResponseLaw.insert (right d (e + f)) * ProverResponseLaw.insert (left e f) := by
      rw [OwfCommit.NPLocalResponse.insert_comp]
      rfl
    rw [fact]
    change (directSum (1 : Matrix.unitaryGroup (Fin d) ℂ)
      (directSum D (1 : Matrix.unitaryGroup (Fin f) ℂ))).val *
        (ProverResponseLaw.insert (right d (e + f)) * ProverResponseLaw.insert (left e f)) =
      ProverResponseLaw.insert (right d (e + f)) * ProverResponseLaw.insert (left e f) * D.val
    rw [← Matrix.mul_assoc,directSum_right,Matrix.mul_assoc,directSum_left,← Matrix.mul_assoc]
  · let d := p.quantum.1
    let e := (response U A P n false p).outDim
    let f := (response U A P n true p).outDim
    have fact : ProverResponseLaw.insert (outCoord p true) =
        ProverResponseLaw.insert (right d (e + f)) * ProverResponseLaw.insert (right e f) := by
      rw [OwfCommit.NPLocalResponse.insert_comp]
      rfl
    rw [fact]
    change (directSum (1 : Matrix.unitaryGroup (Fin d) ℂ)
      (directSum (1 : Matrix.unitaryGroup (Fin e) ℂ) D)).val *
        (ProverResponseLaw.insert (right d (e + f)) * ProverResponseLaw.insert (right e f)) =
      ProverResponseLaw.insert (right d (e + f)) * ProverResponseLaw.insert (right e f) * D.val
    rw [← Matrix.mul_assoc,directSum_right,Matrix.mul_assoc,directSum_right,← Matrix.mul_assoc]

/-- A coherent caller on the shared workspace implements the reflected
response gate whenever it fixes the input sector and produces the native
dilation on the blank output columns. -/
theorem reflect_from_call (W : Matrix.unitaryGroup (Fin (workDim p)) ℂ)
    (fixesInput : W.val * J = J) (initialized : W.val * B = responseColumns p b) :
    (responseGate p b).val = W.val * (blankSwap p b).val * W.valᴴ := by
  change ResponseReflection.matrix J (responseColumns p b) =
    W.val * ResponseReflection.matrix J B * W.valᴴ
  simpa only [fixesInput,initialized] using ResponseReflection.transport J B W

/-- The only supplied equation is the ordinary initialized dilation law.
All identities on the larger common workspace follow from the extension. -/
theorem responseGate_of_unitary (D : Matrix.unitaryGroup (Fin (N).outDim) ℂ)
    (initialized : D.val * OwfCommit.RewindCircuit.zeroEmbedding (N).dim
      (InstrumentDilation.blank (N).action.instrument) = (N).dilation) :
    (responseGate p b).val =
      (extendedCall p b D).val * (blankSwap p b).val * (extendedCall p b D).valᴴ := by
  apply reflect_from_call p b (extendedCall p b D) (extendedCall_input p b D)
  rw [blankColumns,← Matrix.mul_assoc,extendedCall_output,Matrix.mul_assoc,initialized]
  all_goals rfl

end
end OwfCommit.NPResponseOracle
