import V19NPLocalResponse

/-! Opening scores on one response history, with the same verification
and optional bit measurement as the original opening test. -/
namespace OwfCommit.V19NPLocalOpening

open Matrix HamiltonianProtocol EdgeDephasing ResponseMeasurement ProverResponseLaw
open ProverInstruments ArgumentReduction CircuitSoundness RecordedConflict
open V19NPLocalResponse
open scoped Classical ComplexOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 1600

local notation "push" => V19CHVBranchTransport.embed

def screened {d : ℕ} (verify bit : Fin d → Bool) (measureBit : Bool) (ρ : Operator d) : Operator d :=
  if measureBit then XorHybrid.dephase bit (selection verify ρ) else selection verify ρ

def armScore {d : ℕ} (effect : Operator d) (verify bit : Fin d → Bool)
    (measureBit : Bool) (ρ : Operator d) : ℝ :=
  (effect * screened verify bit measureBit ρ).trace.re

theorem openingTest_score (T : OpeningTest) (P : BitProtocol) (n : ℕ) (measureBit : Bool) :
    armScore T.effect (fun i => P.verify n (T.transcript i) (T.bit i) (T.witness i)) T.bit
      measureBit T.state = OpeningMixture.score T P n measureBit := by
  have screened_eq :
      screened (fun i => P.verify n (T.transcript i) (T.bit i) (T.witness i)) T.bit measureBit T.state =
        T.challengeState P n measureBit := by
    ext i j : 1
    cases measureBit <;> cases hi : T.bit i <;> cases hj : T.bit j <;>
      simp [screened,selection,XorHybrid.dephase,OpeningTest.challengeState,hi,hj]
  rw [armScore,screened_eq]
  rfl

private theorem selection_push {d w : ℕ} (f : Fin w ↪ Fin d) (verify : Fin d → Bool)
    (localVerify : Fin w → Bool) (h : ∀ a, verify (f a) = localVerify a) (ρ : Operator w) :
    selection verify (push (ProverResponseLaw.insert f) ρ) =
      push (ProverResponseLaw.insert f) (selection localVerify ρ) := by
  rw [selection_eq_conjugation,selection_eq_conjugation]
  change push (selectionProjector verify) (push (ProverResponseLaw.insert f) ρ) =
    push (ProverResponseLaw.insert f) (push (selectionProjector localVerify) ρ)
  rw [V19CHVBranchTransport.embed_embed,V19CHVBranchTransport.embed_embed,select_intertwines _ _ _ h]

private theorem dephase_push {d w : ℕ} (f : Fin w ↪ Fin d) (bit : Fin d → Bool)
    (localBit : Fin w → Bool) (h : ∀ a, bit (f a) = localBit a) (ρ : Operator w) :
    XorHybrid.dephase bit (push (ProverResponseLaw.insert f) ρ) =
      push (ProverResponseLaw.insert f) (XorHybrid.dephase localBit ρ) := by
  rw [dephase_eq_sum_selection,dephase_eq_sum_selection,V19CHVBranchTransport.embed_sum]
  exact Finset.sum_congr rfl fun value _ => selection_push f _ _ (fun a => by rw [h a]) ρ

open private OwfCommit.NativeResponseSectors.insert_gram from NativeResponseSectors

theorem armScore_push {d w : ℕ} (f : Fin w ↪ Fin d) (E : Operator d) (e : Operator w)
    (effect : E * ProverResponseLaw.insert f = ProverResponseLaw.insert f * e)
    (verify bit : Fin d → Bool) (localVerify localBit : Fin w → Bool)
    (verification : ∀ a, verify (f a) = localVerify a) (openingBit : ∀ a, bit (f a) = localBit a)
    (measureBit : Bool) (ρ : Operator w) :
    armScore E verify bit measureBit (push (ProverResponseLaw.insert f) ρ) =
      armScore e localVerify localBit measureBit ρ := by
  have screen : screened verify bit measureBit (push (ProverResponseLaw.insert f) ρ) =
      push (ProverResponseLaw.insert f) (screened localVerify localBit measureBit ρ) := by
    cases measureBit
    · exact selection_push f _ _ verification ρ
    · simp only [screened,ite_true,selection_push f _ _ verification,dephase_push f _ _ openingBit]
  rw [armScore,armScore,screen]
  let J := ProverResponseLaw.insert f
  let σ := screened localVerify localBit measureBit ρ
  change (E * (J * σ * Jᴴ)).trace.re = (e * σ).trace.re
  have h : E * (J * σ * Jᴴ) = J * (e * σ) * Jᴴ := by
    rw [← Matrix.mul_assoc E, ← Matrix.mul_assoc E, effect, Matrix.mul_assoc J]
  rw [h, Matrix.trace_mul_cycle, show Jᴴ * J = 1 from OwfCommit.NativeResponseSectors.insert_gram f, Matrix.one_mul]

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {P : BitProtocol} {n size : ℕ}

def coherentScore (p : Prepared (U.machines.Memory A n) P n) {m : ℕ} (s : Fin m)
    (past : Fin s.val → Bool) (measureBit : Bool) (ρ : Operator p.quantum.1) : ℝ :=
  let labels := (responseLayout p m false).full.labels
  let V := coherentFilter p s past * responseColumns p false
  armScore (cycleEffect p m)
    (fun a => P.verify n (labels.transcript s a) (labels.measuredBit s a) (labels.witness s a))
    (labels.measuredBit s) measureBit (push V ρ)

variable (index : Fin size ≃ (before U D A P n).support) (m : ℕ)

local notation "Q₀" => (NativeResponseSectors.round index m)
local notation "S₀" => (NativeResponseSectors.sectors index m)
local notation "p[" i "]" => (index i).val

set_option allowUnsafeReducibility true in
attribute [local reducible] NativeResponseSectors.sectors V19NPResponseRegisters.length

/-- The actual coherent opening arm has the local score for each earlier
bit report, with the original verification and continuation effect. -/
theorem coherentScore_eq (i : Fin size) (s : Fin m) (past : Fin s.val → Bool)
    (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    let T := (Q₀).accepted.coherent s
    armScore T.effect (fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a)) T.bit
      measureBit (push (V19NPGraphPreparation.coherentKraus Q₀ s past *
        V19NPResponsePreparation.fullColumns S₀ i) ρ) = coherentScore p[i] s past measureBit ρ := by
  let T := (Q₀).accepted.coherent s
  change armScore T.effect (fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a)) T.bit
    measureBit (push (V19NPGraphPreparation.coherentKraus Q₀ s past *
      V19NPResponsePreparation.fullColumns S₀ i) ρ) = coherentScore p[i] s past measureBit ρ
  rw [coherent_columns index m i s past, ← V19CHVBranchTransport.embed_embed]
  exact armScore_push (historyCoord index i) ((Q₀).projector true) (cycleEffect p[i] m)
    (cycleEffect_intertwines index m i) _ _ _ _
    (coherent_verification_history index m i s) (bit_history index m i s) _ _

open private OwfCommit.ControlledOpening.effect OwfCommit.ControlledOpening.undoPlus
  OwfCommit.ControlledOpening.row_gram from ControlledOpening
open private OwfCommit.RecordedConflict.ControlProgram.reference from RecordedConflict
open private OwfCommit.V19NPResponseRegisters.edgeBit OwfCommit.V19NPResponseRegisters.edgeWitness
  OwfCommit.V19NPResponseRegisters.cycleAt OwfCommit.V19NPResponseRegisters.programFor
  OwfCommit.V19NPResponseRegisters.chosenEdge OwfCommit.V19NPResponseRegisters.extractFor
  OwfCommit.V19NPResponseRegisters.fullAt
  from V19NPResponseRegisters
open private OwfCommit.V19NPGraphPreparation.recordProjector from V19NPGraphPreparation
open private OwfCommit.CircuitSoundness.Length.controlledTest from CircuitSoundness
open private OwfCommit.V19NPLocalResponse.adjoint_intertwines OwfCommit.V19NPLocalResponse.layout_history
  OwfCommit.V19NPLocalResponse.tag_history OwfCommit.V19NPLocalResponse.oneRow
  OwfCommit.V19NPLocalResponse.constantLayout from V19NPLocalResponse

private abbrev Controlled (d : ℕ) := Fin d ⊕ Fin d

private def controlBasis (d : ℕ) : Fin (Fintype.card (Controlled d)) ≃ Controlled d :=
  (Fintype.equivFin _).symm

private def controlEmbedding {d w : ℕ} (f : Fin w ↪ Fin d) :
    Fin (Fintype.card (Controlled w)) ↪ Fin (Fintype.card (Controlled d)) :=
  (controlBasis w).toEmbedding.trans
    ((f.sumMap f).trans (controlBasis d).symm.toEmbedding)

private theorem controlBasis_embedding {d w : ℕ} (f : Fin w ↪ Fin d) (a : Fin (Fintype.card (Controlled w))) :
    controlBasis d (controlEmbedding f a) = Sum.map f f (controlBasis w a) := by
  unfold controlEmbedding
  exact (controlBasis d).apply_symm_apply _

private theorem controlInsertion_blocks {d w : ℕ} (f : Fin w ↪ Fin d) :
    ProverResponseLaw.insert (controlEmbedding f) =
      (fromBlocks (ProverResponseLaw.insert f) 0 0 (ProverResponseLaw.insert f)).submatrix
        (controlBasis d) (controlBasis w) := by
  ext a x : 1
  unfold ProverResponseLaw.insert Matrix.submatrix
  have eq : a = controlEmbedding f x ↔ controlBasis d a = Sum.map f f (controlBasis w x) := by
    rw [← controlBasis_embedding]
    exact (controlBasis d).injective.eq_iff.symm
  simp only [eq]
  cases ha : controlBasis d a <;> cases hx : controlBasis w x <;> simp [fromBlocks,ha,hx]

private theorem effect_blocks {d : ℕ} (V : Matrix.unitaryGroup (Fin d) ℂ) :
    OwfCommit.ControlledOpening.effect V =
      (1 / 2 : ℝ) • fromBlocks (1 : Operator d) V.valᴴ V.val (1 : Operator d) := by
  unfold OwfCommit.ControlledOpening.effect OwfCommit.ControlledOpening.undoPlus
  rw [OwfCommit.ControlledOpening.row_gram]
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    Matrix.conjTranspose_conjTranspose, show V.val * V.valᴴ = 1 from Unitary.coe_mul_star_self V]

private theorem control_effect_intertwines {d w : ℕ} (f : Fin w ↪ Fin d)
    (G : Matrix.unitaryGroup (Fin d) ℂ) (L : Matrix.unitaryGroup (Fin w) ℂ)
    (forward : G.val * ProverResponseLaw.insert f = ProverResponseLaw.insert f * L.val)
    (backward : G.valᴴ * ProverResponseLaw.insert f = ProverResponseLaw.insert f * L.valᴴ) :
    ((OwfCommit.ControlledOpening.effect G).submatrix (controlBasis d) (controlBasis d)) *
      ProverResponseLaw.insert (controlEmbedding f) =
    ProverResponseLaw.insert (controlEmbedding f) *
      ((OwfCommit.ControlledOpening.effect L).submatrix (controlBasis w) (controlBasis w)) := by
  rw [controlInsertion_blocks,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    effect_blocks,effect_blocks,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.mul_one,
    Matrix.one_mul,forward,backward]

private def stack {d w : ℕ} (A B : Matrix (Fin d) (Fin w) ℂ) :
    Matrix (Fin (Fintype.card (Controlled d))) (Fin w) ℂ :=
  Matrix.of fun a => Sum.elim A B (controlBasis d a)

private theorem stack_mul {d w v : ℕ} (A B : Matrix (Fin d) (Fin w) ℂ)
    (C : Matrix (Fin w) (Fin v) ℂ) : stack A B * C = stack (A * C) (B * C) := by
  ext a j : 1
  cases ha : controlBasis d a <;> simp [stack,ha,Matrix.mul_apply]

private theorem control_insert_stack {d w v : ℕ} (f : Fin w ↪ Fin d)
    (A B : Matrix (Fin w) (Fin v) ℂ) :
    ProverResponseLaw.insert (controlEmbedding f) * stack A B =
      stack (ProverResponseLaw.insert f * A) (ProverResponseLaw.insert f * B) := by
  ext a j : 1
  rw [controlInsertion_blocks, Matrix.mul_apply, ← (controlBasis w).symm.sum_comp]
  cases ha : controlBasis d a <;>
    simp [stack,Matrix.submatrix,ha,Fintype.sum_sum_type,Matrix.mul_apply]

private theorem control_preparation {P : BitProtocol} {n : ℕ} (G L : ControlProgram P n)
    (f : Fin L.dim ↪ Fin G.dim)
    (rotation : G.U.val * ProverResponseLaw.insert f = ProverResponseLaw.insert f * L.U.val) :
    G.preparation * ProverResponseLaw.insert f =
      ProverResponseLaw.insert (controlEmbedding f) * L.preparation := by
  change stack 1 G.U.val * ProverResponseLaw.insert f =
    ProverResponseLaw.insert (controlEmbedding f) * stack 1 L.U.val
  rw [stack_mul,control_insert_stack,Matrix.one_mul,Matrix.mul_one,rotation]

private theorem control_scores {P : BitProtocol} {n : ℕ} (G L : ControlProgram P n)
    (f : Fin L.dim ↪ Fin G.dim)
    (forward : G.U.val * ProverResponseLaw.insert f = ProverResponseLaw.insert f * L.U.val)
    (backward : G.U.valᴴ * ProverResponseLaw.insert f = ProverResponseLaw.insert f * L.U.valᴴ)
    (transcript : G.transcript = L.transcript) (bit : ∀ a, G.bit (f a) = L.bit a)
    (witness : ∀ a, G.witness (f a) = L.witness a)
    (measureBit : Bool) (ρ : Operator L.controlDim) :
    let S := OwfCommit.RecordedConflict.ControlProgram.reference G
    let T := OwfCommit.RecordedConflict.ControlProgram.reference L
    armScore S.effect (fun a => P.verify n (S.transcript a) (S.bit a) (S.witness a))
      S.bit measureBit (push (ProverResponseLaw.insert (controlEmbedding f)) ρ) =
        armScore T.effect (fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a))
          T.bit measureBit ρ := by
  let S := OwfCommit.RecordedConflict.ControlProgram.reference G
  let T := OwfCommit.RecordedConflict.ControlProgram.reference L
  have label (a : Fin L.controlDim) :
      S.bit (controlEmbedding f a) = T.bit a ∧
        S.witness (controlEmbedding f a) = T.witness a := by
    change Sum.elim G.bit G.bit (controlBasis G.dim (controlEmbedding f a)) =
      Sum.elim L.bit L.bit (controlBasis L.dim a) ∧
      Sum.elim G.witness G.witness (controlBasis G.dim (controlEmbedding f a)) =
      Sum.elim L.witness L.witness (controlBasis L.dim a)
    rw [controlBasis_embedding]
    cases controlBasis L.dim a with
    | inl i => exact ⟨bit i,witness i⟩
    | inr i => exact ⟨bit i,witness i⟩
  apply armScore_push (controlEmbedding f) S.effect T.effect (control_effect_intertwines f _ _ forward backward)
  · intro a
    have tr : S.transcript (controlEmbedding f a) = T.transcript a := transcript
    rw [tr,(label a).1,(label a).2]
  · exact fun a => (label a).1

private def localCycle (p : Prepared (U.machines.Memory A n) P n) (a : Fin (workDim p)) :
    CycleResponse p.graph.vertices := cycleFromWire p.graph.vertices (responseWord p true a)

private theorem oneRow_response {d m : ℕ} (L : Layout d m) (a : Fin d) :
    (OwfCommit.V19NPLocalResponse.oneRow L a).full.response 0 = L.full.response a := by
  simp only [Layout.full,OwfCommit.V19NPLocalResponse.oneRow]
  cases h : GraphWire.decode (L.vertices a) (L.word a) with
  | none => rfl
  | some r => cases r <;> rfl

private theorem dependent_congr {T : Type} {B : T → Type} (f : (t : T) → B t)
    {x y : T} (eq : x = y) : HEq (f x) (f y) := by
  cases eq
  rfl

private theorem fullAt_history (i : Fin size) (a : Fin (workDim p[i])) :
    OwfCommit.V19NPResponseRegisters.fullAt index m i (historyCoord index i a) =
      (responseLayout p[i] m false).full.response a := by
  unfold OwfCommit.V19NPResponseRegisters.fullAt
  rw [dite_eq_left (OwfCommit.V19NPLocalResponse.tag_history index i a)]
  have h := dependent_congr (fun L : Layout 1 m => L.full.response (0 : Fin 1))
    (OwfCommit.V19NPLocalResponse.layout_history index m false i a)
  simp only [oneRow_response] at h
  exact eq_of_heq ((cast_heq _ _).trans h)

private def decodeFull (vertices : ℕ) (word : Message) : FullResponse vertices :=
  match GraphWire.decode vertices word with
  | some (.full answer) => answer
  | _ => ⟨Equiv.refl _,fun _ => []⟩

private theorem layout_full_response (p : Prepared (U.machines.Memory A n) P n) (m : ℕ)
    (a : Fin (workDim p)) :
    (responseLayout p m false).full.response a = decodeFull p.graph.vertices (responseWord p false a) := by
  simp only [responseLayout,OwfCommit.V19NPLocalResponse.constantLayout,Layout.full,decodeFull]
  cases h : GraphWire.decode p.graph.vertices (responseWord p false a) with
  | none => rfl
  | some r => cases r <;> rfl

/-- The two controlled branches share history-local opening labels.
An edge on the cycle uses its cycle witness. Other edges use the full response. -/
def recordedProgram (p : Prepared (U.machines.Memory A n) P n) (edge : Edge p.graph.vertices) :
    ControlProgram P n where
  dim := workDim p
  transcript := p.transcripts edge
  bit a := decide (edge ∈ (localCycle p a).cycle)
  witness a := if h : edge ∈ (localCycle p a).cycle then (localCycle p a).witness ⟨edge,h⟩
    else (decodeFull p.graph.vertices (responseWord p false a)).witness edge
  origin := false
  U := rotation p

set_option allowUnsafeReducibility true in
attribute [local reducible] recordedProgram OwfCommit.V19NPResponseRegisters.programFor

private def programScore (G : ControlProgram P n) (measureBit : Bool) (ρ : Operator G.controlDim) : ℝ :=
  let T := OwfCommit.RecordedConflict.ControlProgram.reference G
  armScore T.effect (fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a)) T.bit measureBit ρ

/-- The retained full-response input and its rotated copy are the two
arms of the recorded opening, with the original Hadamard amplitudes. -/
def recordedColumns (p : Prepared (U.machines.Memory A n) P n) (edge : Edge p.graph.vertices)
    {m : ℕ} (pattern : Fin m → Bool) :
    Matrix (Fin (recordedProgram p edge).controlDim) (Fin p.quantum.1) ℂ :=
  Real.sqrt (1/2) • ((recordedProgram p edge).preparation *
    (recordedFilter p pattern * responseColumns p false))

def recordedScore (p : Prepared (U.machines.Memory A n) P n) (edge : Edge p.graph.vertices)
    {m : ℕ} (pattern : Fin m → Bool) (measureBit : Bool) (ρ : Operator p.quantum.1) : ℝ :=
  programScore (recordedProgram p edge) measureBit (push (recordedColumns p edge pattern) ρ)

variable (capacity : V19NPResponseRegisters.Capacity index m) (positive : 0 < m)

local notation "L₀" => (V19NPResponseRegisters.length index m capacity positive)

private def originalRecordScore (i : Fin size) (pattern : Fin m → Bool)
    (edge : Option (Edge p[i].graph.vertices)) (measureBit : Bool) (ρ : Operator p[i].quantum.1) : ℝ :=
  let G := OwfCommit.V19NPResponseRegisters.programFor index m i edge
  let extraction := ProverResponseLaw.insert (OwfCommit.V19NPResponseRegisters.extractFor index m i edge)
  let record := OwfCommit.V19NPGraphPreparation.recordProjector L₀ (i,pattern)
  let B := Real.sqrt (1/2) • (G.preparation * extractionᴴ * record * V19NPResponsePreparation.fullColumns S₀ i)
  programScore G measureBit (push B ρ)

private theorem originalRecordScore_eq (i : Fin size) (pattern : Fin m → Bool)
    (edge : Edge p[i].graph.vertices) (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    originalRecordScore index m capacity positive i pattern (some edge) measureBit ρ =
      recordedScore p[i] edge pattern measureBit ρ := by
  let G := OwfCommit.V19NPResponseRegisters.programFor index m i (some edge)
  let L := recordedProgram p[i] edge
  let f := historyCoord index i
  let J := ProverResponseLaw.insert f
  let W := recordedFilter p[i] pattern * responseColumns p[i] false
  let C := ProverResponseLaw.insert (controlEmbedding f)
  have transport : G.U.val * J = J * L.U.val := rotation_intertwines index m i
  have adjoint : G.U.valᴴ * J = J * L.U.valᴴ :=
    OwfCommit.V19NPLocalResponse.adjoint_intertwines J G.U L.U transport
  have placement : G.preparation * J = C * L.preparation := control_preparation G L f transport
  have cols : OwfCommit.V19NPGraphPreparation.recordProjector L₀ (i,pattern) *
      V19NPResponsePreparation.fullColumns S₀ i = J * W := by
    change _ = historyInsertion index i * (recordedFilter p[i] pattern * responseColumns p[i] false)
    simpa only [ite_true] using recorded_columns index m capacity positive i (i,pattern)
  have extract : ProverResponseLaw.insert (OwfCommit.V19NPResponseRegisters.extractFor index m i
        (some edge)) = (1 : Operator (NativeResponseSectors.dimension index)) := by
    ext a b : 1
    change (if a = b then (1 : ℂ) else 0) = (1 : Operator _) a b
    rw [Matrix.one_apply]
  have raw : Real.sqrt (1/2) • (G.preparation *
        (ProverResponseLaw.insert (OwfCommit.V19NPResponseRegisters.extractFor index m i (some edge)))ᴴ *
        OwfCommit.V19NPGraphPreparation.recordProjector L₀ (i,pattern) *
        V19NPResponsePreparation.fullColumns S₀ i) =
      C * recordedColumns p[i] edge pattern := by
    rw [extract,Matrix.conjTranspose_one,Matrix.mul_one,Matrix.mul_assoc G.preparation,cols,
      ← Matrix.mul_assoc G.preparation,placement,Matrix.mul_assoc]
    change Real.sqrt (1/2) • (C * (L.preparation * W)) =
      C * (Real.sqrt (1/2) • (L.preparation * W))
    rw [Matrix.mul_smul]
  change programScore G measureBit (push _ ρ) = programScore L measureBit (push _ ρ)
  rw [raw, ← V19CHVBranchTransport.embed_embed]
  apply control_scores G L f transport adjoint rfl
  · intro a
    change decide (edge ∈ (OwfCommit.V19NPResponseRegisters.cycleAt index m i (f a)).cycle) =
      decide (edge ∈ (localCycle p[i] a).cycle)
    unfold OwfCommit.V19NPResponseRegisters.cycleAt localCycle
    rw [show ((Q₀).layout true).word (f a) = responseWord p[i] true a from word_history index true i a]
  · intro a
    change OwfCommit.V19NPResponseRegisters.edgeWitness index m i edge (historyCoord index i a) =
      (recordedProgram p[i] edge).witness a
    have cy : OwfCommit.V19NPResponseRegisters.cycleAt index m i (historyCoord index i a) =
        localCycle p[i] a := by
      unfold OwfCommit.V19NPResponseRegisters.cycleAt localCycle
      exact congrArg (cycleFromWire p[i].graph.vertices) (word_history index true i a)
    unfold OwfCommit.V19NPResponseRegisters.edgeWitness
    rw [cy,fullAt_history,layout_full_response]

/-- A real recorded branch for this history has the same opening score
as the local two-arm preparation, including verification and the undo-and-plus effect. -/
theorem recordedScore_eq (i : Fin size) (s : Fin m) (k : Fin ((L₀).publicRecords s).size)
    (pattern : Fin m → Bool) (key : (L₀).registers.blocks.publicIndex k = (i,pattern))
    (edge : Edge p[i].graph.vertices) (hit : (edgeOrder p[i].graph.vertices)[s.val]? = some edge)
    (zero : pattern s = false) (measureBit : Bool) (ρ : Operator p[i].quantum.1) :
    let T := OwfCommit.CircuitSoundness.Length.controlledTest L₀ s k
    armScore T.effect (fun a => P.verify n (T.transcript a) (T.bit a) (T.witness a)) T.bit
      measureBit (push (V19NPGraphPreparation.recordedKraus L₀ s k *
        V19NPResponsePreparation.fullColumns S₀ i) ρ) =
      recordedScore p[i] edge pattern measureBit ρ := by
  let W := (L₀).registers.blocks.publicIndex k
  have chosen : OwfCommit.V19NPResponseRegisters.chosenEdge index m s (i,pattern) = some edge := by
    simp [OwfCommit.V19NPResponseRegisters.chosenEdge,zero,hit]
  let evaluate (a : (L₀).registers.blocks.PublicKey) :=
    let q := OwfCommit.V19NPResponseRegisters.chosenEdge index m s a
    let G := OwfCommit.V19NPResponseRegisters.programFor index m a.1 q
    let E := ProverResponseLaw.insert (OwfCommit.V19NPResponseRegisters.extractFor index m a.1 q)
    let B := Real.sqrt (1/2) •
      (G.preparation * Eᴴ * OwfCommit.V19NPGraphPreparation.recordProjector L₀ a)
    programScore G measureBit (push (B * V19NPResponsePreparation.fullColumns S₀ i) ρ)
  change evaluate W = _
  rw [show W = (i,pattern) from key]
  unfold evaluate
  rw [chosen]
  simpa only [Matrix.smul_mul,originalRecordScore] using
    originalRecordScore_eq index m capacity positive i pattern edge measureBit ρ

theorem recordedKraus_foreign (i : Fin size) (s : Fin m) (k : Fin ((L₀).publicRecords s).size)
    (foreign : ((L₀).registers.blocks.publicIndex k).1 ≠ i) :
    V19NPGraphPreparation.recordedKraus L₀ s k * V19NPResponsePreparation.fullColumns S₀ i = 0 := by
  have projected := recorded_columns index m capacity positive i ((L₀).registers.blocks.publicIndex k)
  rw [ite_eq_right foreign,Matrix.zero_mul,Matrix.mul_zero] at projected
  unfold V19NPGraphPreparation.recordedKraus
  rw [Matrix.smul_mul,Matrix.mul_assoc _ _ (V19NPResponsePreparation.fullColumns S₀ i),
    projected,Matrix.mul_zero,smul_zero]

theorem recordedKraus_inactive (s : Fin m) (k : Fin ((L₀).publicRecords s).size)
    (inactive : OwfCommit.V19NPResponseRegisters.chosenEdge index m s
      ((L₀).registers.blocks.publicIndex k) = none) :
    V19NPGraphPreparation.recordedKraus L₀ s k = 0 := by
  have dimension : (OwfCommit.CircuitSoundness.Length.controlledTest L₀ s k).dim = 0 := by
    let key := (L₀).registers.blocks.publicIndex k
    change (OwfCommit.V19NPResponseRegisters.programFor index m key.1
      (OwfCommit.V19NPResponseRegisters.chosenEdge index m s key)).controlDim = 0
    rw [show OwfCommit.V19NPResponseRegisters.chosenEdge index m s key = none from inactive]
    simp [OwfCommit.V19NPResponseRegisters.programFor,ControlProgram.controlDim]
  ext a j : 1
  exact (Fin.cast dimension a).elim0

section Live

variable (U) (A) (P) (n)

local notation "live[" x "," G "," j "," t "," c "," σ "]" =>
  (Prepared.live x G j t ⟨_,c,σ⟩ : Prepared (U.machines.Memory A n) P n)

theorem coherentScore_live_state_independent (x : Message) (G : GraphInstance) (j : ℕ)
    (t : Commitments G.vertices) {d : ℕ} (c : U.Control A n) (σ τ : State d)
    {m : ℕ} (s : Fin m) (past : Fin s.val → Bool) (measureBit : Bool) (ρ : Operator d) :
    coherentScore live[x,G,j,t,c,σ] s past measureBit ρ =
      coherentScore live[x,G,j,t,c,τ] s past measureBit ρ := by
  obtain ⟨columns,rotation,full⟩ := live_state_independent U A P n x G j t c σ τ m false
  obtain ⟨_,_,cycle⟩ := live_state_independent U A P n x G j t c σ τ m true
  simp only [coherentScore,cycleEffect,coherentFilter,columns,rotation,full,cycle]
  rfl

theorem recordedProgram_live_state_independent (x : Message) (G : GraphInstance) (j : ℕ)
    (t : Commitments G.vertices) {d : ℕ} (c : U.Control A n) (σ τ : State d)
    (edge : Edge G.vertices) :
    recordedProgram live[x,G,j,t,c,σ] edge = recordedProgram live[x,G,j,t,c,τ] edge := by
  obtain ⟨_,rotation,full⟩ := live_state_independent U A P n x G j t c σ τ 0 false
  obtain ⟨_,_,cycle⟩ := live_state_independent U A P n x G j t c σ τ 0 true
  have cycleWord : responseWord live[x,G,j,t,c,σ] true = responseWord live[x,G,j,t,c,τ] true :=
    congrArg Layout.word cycle
  have fullWord : responseWord live[x,G,j,t,c,σ] false = responseWord live[x,G,j,t,c,τ] false :=
    congrArg Layout.word full
  unfold recordedProgram localCycle
  rw [rotation,fullWord,cycleWord]
  all_goals (simp only [Prepared.graph,Prepared.transcripts]; rfl)

theorem recordedScore_live_state_independent (x : Message) (G : GraphInstance) (j : ℕ)
    (t : Commitments G.vertices) {d : ℕ} (c : U.Control A n) (σ τ : State d)
    (edge : Edge G.vertices) {m : ℕ} (pattern : Fin m → Bool) (measureBit : Bool) (ρ : Operator d) :
    recordedScore live[x,G,j,t,c,σ] edge pattern measureBit ρ =
      recordedScore live[x,G,j,t,c,τ] edge pattern measureBit ρ := by
  obtain ⟨columns,_,full⟩ := live_state_independent U A P n x G j t c σ τ m false
  have program := recordedProgram_live_state_independent U A P n x G j t c σ τ edge
  simp only [recordedScore,recordedColumns,recordedFilter,columns,full]
  let p := live[x,G,j,t,c,τ]
  let V := recordedFilter p pattern * responseColumns p false
  let run (J : {J : ControlProgram P n // J.dim = workDim p}) : ℝ :=
    let columns := cast (congrArg (fun w => Matrix (Fin w) (Fin d) ℂ) J.property.symm) V
    programScore J.val measureBit (push (Real.sqrt (1/2) • (J.val.preparation * columns)) ρ)
  change run ⟨recordedProgram live[x,G,j,t,c,σ] edge,rfl⟩ =
    run ⟨recordedProgram live[x,G,j,t,c,τ] edge,rfl⟩
  exact congrArg run (Subtype.ext program)

end Live

end
end OwfCommit.V19NPLocalOpening
