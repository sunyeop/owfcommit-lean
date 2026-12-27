import OwfCommit.Arguments.Provers.RegisteredOpening
import OwfCommit.Arguments.Provers.ResponseOracle

/-! The two continuation effects of a graph-opening leaf have explicit
projective readouts. The same readout works in the tagged row register. -/
namespace OwfCommit.NPLeafReadout

open Matrix HamiltonianProtocol ArgumentReduction ProverInstruments ProverResponseLaw
open ResponseMeasurement RecordedConflict EdgeDephasing NativeSenderOpening ClassicalInteraction
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000
set_option maxRecDepth 1600

open private OwfCommit.ResponseMeasurement.proj_sq OwfCommit.ResponseMeasurement.proj_star
  from OwfCommit.Quantum.ResponseMeasurement
open private OwfCommit.NPLocalOpening.effect_blocks OwfCommit.NPLocalOpening.controlBasis
  from OwfCommit.Arguments.Provers.LocalOpening
open private OwfCommit.ControlledOpening.effect from OwfCommit.Quantum.ControlledOpening
open private OwfCommit.RecordedConflict.ControlProgram.reference from OwfCommit.Recording.RecordedConflict
open private OwfCommit.OpeningMixture.coords from OwfCommit.Opening.OpeningMixture
open private OwfCommit.NPResponseLeaf.branches OwfCommit.NPResponseLeaf.programAt
  OwfCommit.NPResponseLeaf.edgeAt OwfCommit.NPResponseLeaf.liveRow from OwfCommit.Arguments.Provers.ResponseLeaf
open private OwfCommit.SourceStopExecution.Quantum.projector from OwfCommit.Recording.SourceStopExecution

/-- Apply a unitary, then read a Boolean predicate of the output basis. -/
structure Plan (d : ℕ) where
  gate : Matrix.unitaryGroup (Fin d) ℂ
  accept : Fin d → Bool

variable {d e : ℕ}

def Plan.effect (Q : Plan d) : Operator d :=
  Q.gate.valᴴ * selectionProjector Q.accept * Q.gate.val

theorem Plan.hermitian (Q : Plan d) : Q.effectᴴ = Q.effect := by
  simp only [Plan.effect,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    OwfCommit.ResponseMeasurement.proj_star,Matrix.mul_assoc]

theorem Plan.square (Q : Plan d) : Q.effect * Q.effect = Q.effect := by
  let V := Q.gate.val
  let A := selectionProjector Q.accept
  change (Vᴴ * A * V) * (Vᴴ * A * V) = Vᴴ * A * V
  calc
    _ = Vᴴ * (A * (V * Vᴴ) * A) * V := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show V * Vᴴ = 1 from Unitary.coe_mul_star_self Q.gate, Matrix.mul_one,
        show A * A = A from OwfCommit.ResponseMeasurement.proj_sq Q.accept]

private theorem complement_square {E : Operator d} (sq : E * E = E) :
    (1 - E) * (1 - E) = 1 - E := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,sq,sub_self,sub_zero]

def projectiveInstrument (E : Operator d) (star : Eᴴ = E) (square : E * E = E) :
    Instrument Bool d where
  rank _ := 1
  kraus b _ := if b then E else 1 - E
  complete := by
    have compStar : (1 - E)ᴴ = 1 - E := by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,star]
    simp only [Fintype.sum_bool,Fintype.sum_unique,Bool.false_eq_true,ite_true,ite_false,
      star,compStar,square,complement_square square]
    abel

def Plan.instrument (Q : Plan d) : Instrument Bool d :=
  projectiveInstrument Q.effect Q.hermitian Q.square

theorem Plan.readEffect (Q : Plan d) (b : Bool) :
    NativeSenderOpening.readEffect Q.instrument b = if b then Q.effect else 1 - Q.effect := by
  unfold Plan.instrument NativeSenderOpening.readEffect projectiveInstrument
  rw [Fintype.sum_unique]
  have compStar : (1 - Q.effect)ᴴ = 1 - Q.effect := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Q.hermitian]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,compStar,Q.hermitian,Q.square,
    complement_square Q.square]

/-- The Kraus maps are implemented by the gate, a coarse Boolean basis
measurement, and the inverse gate. The whole basis value stays unmeasured. -/
theorem Plan.kraus_conjugate (Q : Plan d) (b : Bool) (k : Fin 1) :
    Q.instrument.kraus b k =
      Q.gate.valᴴ * (SourceStopExecution.Quantum.measure Q.accept).kraus b k * Q.gate.val := by
  cases b
  · have complement : OwfCommit.SourceStopExecution.Quantum.projector Q.accept false =
        1 - selectionProjector Q.accept := by
      rw [OwfCommit.SourceStopExecution.Quantum.projector,selectionProjector,← Matrix.diagonal_one,
        Matrix.diagonal_sub]
      congr 1
      funext a
      cases Q.accept a <;> simp
    change 1 - Q.effect =
      Q.gate.valᴴ * OwfCommit.SourceStopExecution.Quantum.projector Q.accept false * Q.gate.val
    rw [complement,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      show Q.gate.valᴴ * Q.gate.val = 1 from Unitary.coe_star_mul_self Q.gate]
    rfl
  · rfl

def Plan.reject (d : ℕ) : Plan d := ⟨1,fun _ => false⟩

@[simp] theorem Plan.reject_effect (d : ℕ) : (Plan.reject d).effect = 0 := by
  simp [Plan.reject,Plan.effect,selectionProjector]

def Plan.combine {ι : Type} [Fintype ι] {width : ι → ℕ} {n : ℕ}
    (axes : Fin n ≃ (Σ i, Fin (width i))) (localPlan : ∀ i, Plan (width i)) : Plan n where
  gate := by
    let G (i : ι) := (localPlan i).gate.val
    refine ⟨(blockDiagonal' G).submatrix axes axes,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
    have gram : (fun i => (G i)ᴴ * G i) = 1 := by
      funext i
      exact Unitary.coe_star_mul_self (localPlan i).gate
    rw [gram,Matrix.blockDiagonal'_one,Matrix.submatrix_one_equiv]
  accept a := (localPlan (axes a).1).accept (axes a).2

theorem Plan.combine_effect {ι : Type} [Fintype ι] {width : ι → ℕ} {n : ℕ}
    (axes : Fin n ≃ (Σ i, Fin (width i))) (localPlan : ∀ i, Plan (width i)) :
    (Plan.combine axes localPlan).effect =
      (blockDiagonal' fun i => (localPlan i).effect).submatrix axes axes := by
  let G := fun i => (localPlan i).gate.val
  let Δ := fun i => selectionProjector (localPlan i).accept
  have diagonal : selectionProjector (Plan.combine axes localPlan).accept =
      (blockDiagonal' Δ).submatrix axes axes := by
    unfold Δ selectionProjector
    rw [Matrix.blockDiagonal'_diagonal,Matrix.submatrix_diagonal_equiv]
    rfl
  change ((blockDiagonal' G).submatrix axes axes)ᴴ *
    selectionProjector (Plan.combine axes localPlan).accept * (blockDiagonal' G).submatrix axes axes = _
  rw [diagonal,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_mul]
  rfl

private theorem blockDiagonal_decidable {ι : Type} {width : ι → ℕ}
    (M : (i : ι) → Operator (width i)) (a b : DecidableEq ι) :
    @Matrix.blockDiagonal' ι (fun i => Fin (width i)) (fun i => Fin (width i)) ℂ a _ M =
      @Matrix.blockDiagonal' ι (fun i => Fin (width i)) (fun i => Fin (width i)) ℂ b _ M := by
  cases Subsingleton.elim a b
  rfl

section Recorded

private abbrev ControlBasis (d : ℕ) := Fin d ⊕ Fin d

private def unscaledPlus (V : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (ControlBasis d) (ControlBasis d) ℂ :=
  fromBlocks 1 V.valᴴ 1 (-V.valᴴ)

private def plusMatrix (V : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (ControlBasis d) (ControlBasis d) ℂ :=
  Real.sqrt (1 / 2) • unscaledPlus V

private theorem half_amplitude :
    Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = (1 / 2 : ℝ) := by
  rw [← pow_two,Real.sq_sqrt (by norm_num)]

private theorem half_two_blocks :
    (1 / 2 : ℝ) • fromBlocks ((1 : Operator d) + 1) 0 0 ((1 : Operator d) + 1) = 1 := by
  rw [← Matrix.fromBlocks_one]
  ext i j : 1
  cases i <;> cases j <;>
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.zero_apply,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂] <;> module

private theorem plus_gram (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (plusMatrix V)ᴴ * plusMatrix V = 1 := by
  rw [plusMatrix,Matrix.conjTranspose_smul,star_trivial,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,half_amplitude,unscaledPlus,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_neg,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,Matrix.neg_mul,neg_neg,add_neg_cancel,
    show V.val * V.valᴴ = 1 from Unitary.coe_mul_star_self V]
  exact half_two_blocks

private def undoSecond (V : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (ControlBasis d) (ControlBasis d) ℂ :=
  fromBlocks 1 0 0 V.valᴴ

/-- The recorded readout first undoes the cycle rotation on arm one
and then applies the ordinary two-arm Hadamard. -/
theorem plusMatrix_factor (V : Matrix.unitaryGroup (Fin d) ℂ) :
    plusMatrix V = plusMatrix (1 : Matrix.unitaryGroup (Fin d) ℂ) * undoSecond V := by
  unfold plusMatrix unscaledPlus undoSecond
  rw [Matrix.smul_mul,Matrix.fromBlocks_multiply]
  change Real.sqrt (1 / 2) • fromBlocks 1 V.valᴴ 1 (-V.valᴴ) =
    Real.sqrt (1 / 2) • fromBlocks ((1 : Operator d) * 1 + (1 : Operator d)ᴴ * 0)
      (1 * 0 + (1 : Operator d)ᴴ * V.valᴴ) (1 * 1 + (-(1 : Operator d)ᴴ) * 0)
      (1 * 0 + (-(1 : Operator d)ᴴ) * V.valᴴ)
  simp only [Matrix.conjTranspose_one,Matrix.mul_zero,Matrix.one_mul,zero_add,add_zero,Matrix.neg_mul]

private def readZero (d : ℕ) : Matrix (ControlBasis d) (ControlBasis d) ℂ :=
  fromBlocks (1 : Operator d) 0 0 (0 : Operator d)

private theorem readZero_diagonal :
    readZero d = Matrix.diagonal (fun a : ControlBasis d => Sum.elim (fun _ => 1) (fun _ => 0) a) := by
  calc
    readZero d = fromBlocks (Matrix.diagonal fun _ : Fin d => (1 : ℂ)) 0 0
      (Matrix.diagonal fun _ : Fin d => (0 : ℂ)) := by rw [Matrix.diagonal_one,Matrix.diagonal_zero]; rfl
    _ = _ := Matrix.fromBlocks_diagonal _ _

private theorem plus_read (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (plusMatrix V)ᴴ * readZero d * plusMatrix V = OwfCommit.ControlledOpening.effect V := by
  rw [OwfCommit.NPLocalOpening.effect_blocks,plusMatrix,Matrix.conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,half_amplitude,
    unscaledPlus,readZero,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_neg,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    show V.val * V.valᴴ = 1 from Unitary.coe_mul_star_self V]

variable {P : BitProtocol} {n : ℕ}

def recordedPlan (G : ControlProgram P n) : Plan G.controlDim where
  gate := by
    let e := OwfCommit.NPLocalOpening.controlBasis G.dim
    refine ⟨(plusMatrix G.U).submatrix e e,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      plus_gram,Matrix.submatrix_one_equiv]
  accept a := Sum.elim (fun _ => true) (fun _ => false) (OwfCommit.NPLocalOpening.controlBasis G.dim a)

theorem recordedPlan_effect (G : ControlProgram P n) :
    (recordedPlan G).effect = (OwfCommit.RecordedConflict.ControlProgram.reference G).effect := by
  let e := OwfCommit.NPLocalOpening.controlBasis G.dim
  have diagonal : selectionProjector (recordedPlan G).accept = (readZero G.dim).submatrix e e := by
    rw [selectionProjector,readZero_diagonal,Matrix.submatrix_diagonal_equiv]
    congr 1
    funext a
    change (if Sum.elim (fun _ => true) (fun _ => false) (e a) then (1 : ℂ) else 0) =
      Sum.elim (fun _ => 1) (fun _ => 0) (e a)
    cases e a <;> rfl
  change ((plusMatrix G.U).submatrix e e)ᴴ *
    selectionProjector (recordedPlan G).accept * (plusMatrix G.U).submatrix e e = _
  rw [diagonal,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,plus_read]
  rfl

end Recorded

section Leaf

variable {R : Relation} {U : Family R} {A : U.Program} {P : BitProtocol} {n : ℕ}

def cyclePlan (p : Prepared (U.machines.Memory A n) P n) (m : ℕ) :
    Plan (NPLocalResponse.workDim p) :=
  ⟨NPLocalResponse.rotation p,(NPLocalResponse.responseLayout p m true).flag P n true⟩

theorem cyclePlan_effect (p : Prepared (U.machines.Memory A n) P n) (m : ℕ) :
    (cyclePlan p m).effect = NPLocalResponse.cycleEffect p m := rfl

private def armPlan (p : Prepared (U.machines.Memory A n) P n) {m : ℕ} (s : Fin m) :
    (b : Bool) → Plan (OwfCommit.NPResponseLeaf.branches p s b).dim
  | false => cyclePlan p m
  | true => recordedPlan (OwfCommit.NPResponseLeaf.programAt p (OwfCommit.NPResponseLeaf.edgeAt p s))

private theorem armPlan_effect (p : Prepared (U.machines.Memory A n) P n) {m : ℕ}
    (s : Fin m) (b : Bool) : (armPlan p s b).effect = (OwfCommit.NPResponseLeaf.branches p s b).effect := by
  cases b
  · rfl
  · exact recordedPlan_effect _

def leafPlan (p : Prepared (U.machines.Memory A n) P n) {m : ℕ} (s : Fin m) :
    Plan (NPResponseLeaf.labels p s).dim :=
  Plan.combine (OwfCommit.OpeningMixture.coords (OwfCommit.NPResponseLeaf.branches p s)) (armPlan p s)

theorem leafPlan_effect (p : Prepared (U.machines.Memory A n) P n) {m : ℕ} (s : Fin m) :
    (leafPlan p s).effect = (NPResponseLeaf.labels p s).effect := by
  rw [leafPlan,Plan.combine_effect]
  simp only [armPlan_effect,NPResponseLeaf.labels,OpeningMixture.mix]
  let ax := OwfCommit.OpeningMixture.coords (OwfCommit.NPResponseLeaf.branches p s)
  exact congrArg (fun M => M.submatrix ax ax) (blockDiagonal_decidable _ _ _)

open NPRowRegister

variable (U A P n) (T : NPRowRegister.Register (U.Control A n))

def rowPlan {m : ℕ} (i : Fin m × T.Key) : Plan (NPRegisteredOpening.leaf U A P n T i).dim :=
  let r := i.2.val
  leafPlan (OwfCommit.NPResponseLeaf.liveRow U A P n r.statement r.graph r.repetition r.commitments
    (T.dim_pos r i.2.property) r.control) i.1

theorem rowPlan_effect {m : ℕ} (i : Fin m × T.Key) :
    (rowPlan U A P n T i).effect = (NPRegisteredOpening.leaf U A P n T i).effect :=
  leafPlan_effect _ _

def sharedPlan (m : ℕ) : Plan (NPRegisteredOpening.shared U A P n T m).dim :=
  Plan.combine (OwfCommit.OpeningMixture.coords (NPRegisteredOpening.leaf (m := m) U A P n T))
    (rowPlan U A P n T)

theorem sharedPlan_effect (m : ℕ) :
    (sharedPlan U A P n T m).effect = (NPRegisteredOpening.shared U A P n T m).effect := by
  rw [sharedPlan,Plan.combine_effect]
  simp only [rowPlan_effect,NPRegisteredOpening.shared,NPLeafBlocks.test,OpeningMixture.mix]

end Leaf

section Installed

open private OwfCommit.NPOpeningAttack.Preparation.readout
  OwfCommit.NPOpeningAttack.Preparation.effectInstrument
  OwfCommit.NPOpeningAttack.Preparation.padEffect
  OwfCommit.NPOpeningAttack.Preparation.outputIndex from OwfCommit.Arguments.Provers.OpeningAttack

local notation "outAxis" => OwfCommit.NPOpeningAttack.Preparation.outputIndex

/-- The extra output sector denotes failed preparation and always rejects. -/
def Plan.pad (Q : Plan e) (d : ℕ) : Plan (e + d) where
  gate := NPResponseOracle.directSum Q.gate 1
  accept a := Sum.elim Q.accept (fun _ => false) (outAxis e d a)

theorem Plan.pad_effect (Q : Plan e) (d : ℕ) :
    (Q.pad d).effect = OwfCommit.NPOpeningAttack.Preparation.padEffect (d := d) Q.effect := by
  let ax := outAxis e d
  let G := fromBlocks Q.gate.val 0 0 (1 : Operator d)
  let Δ := fromBlocks (selectionProjector Q.accept) 0 0 (0 : Operator d)
  have diagonal : selectionProjector (Q.pad d).accept = Δ.submatrix ax ax := by
    unfold Δ selectionProjector
    rw [← Matrix.diagonal_zero,Matrix.fromBlocks_diagonal,Matrix.submatrix_diagonal_equiv]
    congr 1
    funext a
    change (if Sum.elim Q.accept (fun _ => false) (ax a) then (1 : ℂ) else 0) =
      Sum.elim (fun b => if Q.accept b then 1 else 0) (fun _ => 0) (ax a)
    cases ax a <;> rfl
  change (G.submatrix ax ax)ᴴ * selectionProjector (Q.pad d).accept * G.submatrix ax ax =
    (fromBlocks Q.effect 0 0 (0 : Operator d)).submatrix ax ax
  rw [diagonal,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  unfold G Δ Plan.effect
  simp only [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.conjTranspose_zero,
    Matrix.conjTranspose_one,Matrix.mul_zero,Matrix.zero_mul,add_zero]

private theorem projective_sqrt {E : Operator d} (star : Eᴴ = E) (square : E * E = E) :
    CFC.sqrt E = E := by
  have h := Matrix.posSemidef_conjTranspose_mul_self E
  rw [star,square] at h
  exact CFC.sqrt_unique square h.nonneg

private theorem projective_complement_sqrt {E : Operator d} (star : Eᴴ = E) (square : E * E = E) :
    CFC.sqrt (1 - E) = 1 - E := by
  apply projective_sqrt
  · rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,star]
  · exact complement_square square

private theorem instrument_ext {I J : Instrument Bool d} (ranks : I.rank = J.rank)
    (kraus : HEq I.kraus J.kraus) : I = J := by
  cases I
  cases J
  cases ranks
  cases kraus
  rfl

/-- The physical projective instrument equals the installer’s spectral
instrument, including both postmeasurement Kraus maps. -/
theorem readout_eq (Q : Plan e) (d : ℕ) (E : Operator e) (pos : E.PosSemidef)
    (comp : (1 - E).PosSemidef) (exactEffect : Q.effect = E) :
    OwfCommit.NPOpeningAttack.Preparation.readout (d := d) E pos comp = (Q.pad d).instrument := by
  refine instrument_ext (I := OwfCommit.NPOpeningAttack.Preparation.readout (d := d) E pos comp)
    (J := (Q.pad d).instrument) rfl ?_
  apply heq_of_eq
  funext b k
  change (if b then CFC.sqrt (OwfCommit.NPOpeningAttack.Preparation.padEffect (d := d) E)
    else CFC.sqrt (1 - OwfCommit.NPOpeningAttack.Preparation.padEffect (d := d) E)) =
    if b then (Q.pad d).effect else 1 - (Q.pad d).effect
  rw [← exactEffect,← Q.pad_effect d,projective_sqrt (Q.pad d).hermitian (Q.pad d).square,
    projective_complement_sqrt (Q.pad d).hermitian (Q.pad d).square]

theorem installed_readout (C : Circuit) (S : OpeningTest) (Q : Plan S.dim)
    (effect : Q.effect = S.effect)
    (finish : Transcript → C.Control → NPOpeningAttack.Preparation C.memory S.dim)
    (t : Transcript) (c : C.Control) :
    (NPOpeningAttack.install C S finish).distinguish t c = (Q.pad C.memory).instrument :=
  readout_eq Q C.memory S.effect S.effect_pos S.effect_le_one effect

end Installed

section Registered

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (U : Family R) (A : U.Program) (n : ℕ) (T : NPRowRegister.Register (U.Control A n))
  (D : WitnessPreservingReduction K R) (gens : U.Program → ℕ → NPGenerator.Generator R)
  (width : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c * (n + 1) ^ k)
  (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

local notation "wire" => PublicTheorem.protocol key f
local notation "family" => NPGenerator.install U gens
local notation "count" => NPGenerator.slots U gens D width A n
local notation "sender" => NPRegisteredOpening.circuit U A n T D gens width key f

/-- The registered streaming sender uses the tagged leaf readout with
the preparation's failure sector projected out. -/
theorem registered_readout (t : Transcript) (c : (sender).Control) :
    (sender).distinguish t c =
      ((sharedPlan family A wire n T count).pad (sender).memory).instrument := by
  unfold NPRegisteredOpening.circuit NPStreamMixture.guardedCircuit
  exact installed_readout _ _ _ (sharedPlan_effect family A wire n T count) _ t c

end Registered

end
end OwfCommit.NPLeafReadout
