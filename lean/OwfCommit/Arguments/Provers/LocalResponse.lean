import OwfCommit.Arguments.Provers.GraphPreparation
import OwfCommit.Arguments.Provers.ResponsePreparation
import OwfCommit.Arguments.Provers.ResponseRegisters
import OwfCommit.Extraction.CHV.BranchTransport

/-! The full and cycle response workspaces and operations for one history
depend only on that history's two native response instruments. -/
namespace OwfCommit.NPLocalResponse

open Matrix HamiltonianProtocol EdgeDephasing ResponseMeasurement ProverResponseLaw
open ProverInstruments ArgumentReduction CircuitSoundness
open scoped Classical ComplexOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000
set_option maxRecDepth 1600

open private OwfCommit.NativeResponseSectors.insert_gram OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry OwfCommit.NativeResponseSectors.insert_mul_outside
  OwfCommit.NativeResponseSectors.coordinate OwfCommit.NativeResponseSectors.tag
  OwfCommit.NativeResponseSectors.word OwfCommit.NativeResponseSectors.word_output
  OwfCommit.NativeResponseSectors.output OwfCommit.NativeResponseSectors.localGate
  OwfCommit.NativeResponseSectors.gate from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NativeResponseSectors.rotation from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NativeResponseSectors.layout from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NPGraphPreparation.earlier OwfCommit.NPGraphPreparation.eligible
  OwfCommit.NPGraphPreparation.recordProjector OwfCommit.NPGraphPreparation.keyMatch
  from OwfCommit.Arguments.Provers.GraphPreparation
open private OwfCommit.ProverResponseLaw.eraseControl from OwfCommit.Arguments.Graph.ProverResponseLaw

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {P : BitProtocol} {n size : ℕ}

abbrev workDim (p : Prepared (U.machines.Memory A n) P n) : ℕ :=
  p.quantum.1 + ((response U A P n false p).outDim + (response U A P n true p).outDim)

def initCoord (p : Prepared (U.machines.Memory A n) P n) :
    Fin p.quantum.1 ↪ Fin (workDim p) :=
  ⟨fun a => finSumFinEquiv (.inl a), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩

def outCoord (p : Prepared (U.machines.Memory A n) P n) (b : Bool) :
    Fin (response U A P n b p).outDim ↪ Fin (workDim p) := by
  cases b
  · exact ⟨fun a => finSumFinEquiv (.inr (finSumFinEquiv (.inl a))), fun _ _ h =>
      Sum.inl.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))⟩
  · exact ⟨fun a => finSumFinEquiv (.inr (finSumFinEquiv (.inr a))), fun _ _ h =>
      Sum.inr.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))⟩

def responseColumns (p : Prepared (U.machines.Memory A n) P n) (b : Bool) :
    Matrix (Fin (workDim p)) (Fin p.quantum.1) ℂ :=
  ProverResponseLaw.insert (outCoord p b) * (response U A P n b p).dilation

theorem responseColumns_gram (p : Prepared (U.machines.Memory A n) P n) (b : Bool) :
    (responseColumns p b)ᴴ * responseColumns p b = 1 := by
  unfold responseColumns
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ProverResponseLaw.insert (outCoord p b))ᴴ, OwfCommit.NativeResponseSectors.insert_gram, Matrix.one_mul]
  exact InstrumentDilation.embed_isometry _

theorem responseColumns_disjoint (p : Prepared (U.machines.Memory A n) P n) (b : Bool) :
    (ProverResponseLaw.insert (initCoord p))ᴴ * responseColumns p b = 0 := by
  unfold responseColumns
  rw [← Matrix.mul_assoc,ResponseReflection.disjoint,Matrix.zero_mul]
  cases b <;> intro a y same <;> cases finSumFinEquiv.injective same

/-- The explicit reflection exchanges the input and response columns and
fixes their common orthogonal complement. -/
def responseGate (p : Prepared (U.machines.Memory A n) P n) (b : Bool) :
    Matrix.unitaryGroup (Fin (workDim p)) ℂ :=
  ResponseReflection.gate _ _ (OwfCommit.NativeResponseSectors.insert_gram _)
    (responseColumns_gram p b) (responseColumns_disjoint p b)

theorem responseGate_initialized (p : Prepared (U.machines.Memory A n) P n) (b : Bool) :
    (responseGate p b : Operator _) * ProverResponseLaw.insert (initCoord p) = responseColumns p b :=
  ResponseReflection.initialized _ _ (OwfCommit.NativeResponseSectors.insert_gram _)
    (responseColumns_disjoint p b)

/-- Undo the full response and then run the cycle response on this history. -/
def rotation (p : Prepared (U.machines.Memory A n) P n) : Matrix.unitaryGroup (Fin (workDim p)) ℂ :=
  responseGate p true * (responseGate p false)⁻¹

private theorem cancel_reverse {G : Type} [Group G] (a b : G) : (a * b⁻¹) * b = a := by
  simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem rotation_columns (p : Prepared (U.machines.Memory A n) P n) :
    (rotation p : Operator _) * responseColumns p false = responseColumns p true := by
  rw [← responseGate_initialized p false, ← Matrix.mul_assoc, ← responseGate_initialized p true]
  change (rotation p * responseGate p false).val * ProverResponseLaw.insert (initCoord p) =
    (responseGate p true).val * ProverResponseLaw.insert (initCoord p)
  rw [show rotation p * responseGate p false = responseGate p true from
    cancel_reverse (responseGate p true) (responseGate p false)]

variable (index : Fin size ≃ (before U D A P n).support) (m : ℕ)

local notation "p[" i "]" => (index i).val
local notation "S₀" => (OwfCommit.NativeResponseSectors.sectors index m)
local notation "Q₀" => (OwfCommit.NativeResponseSectors.round index m)

def historyCoord (i : Fin size) : Fin (workDim p[i]) ↪ Fin (OwfCommit.NativeResponseSectors.dimension index) :=
  ⟨fun a => OwfCommit.NativeResponseSectors.coordinate index ⟨i,a⟩, fun _ _ h =>
    (Sigma.mk.inj_iff.mp ((OwfCommit.NativeResponseSectors.coordinate index).injective h)).2.eq⟩

def historyInsertion (i : Fin size) := ProverResponseLaw.insert (historyCoord index i)

theorem historyInsertion_gram (i : Fin size) :
    (historyInsertion index i)ᴴ * historyInsertion index i = 1 :=
  OwfCommit.NativeResponseSectors.insert_gram _

private theorem tag_history (i : Fin size) (a : Fin (workDim p[i])) :
    OwfCommit.NativeResponseSectors.tag index (historyCoord index i a) = i :=
  congrArg Sigma.fst ((OwfCommit.NativeResponseSectors.coordinate index).symm_apply_apply ⟨i,a⟩)

private theorem block_intertwines (M : (i : Fin size) → Operator (workDim p[i])) (i : Fin size) :
    (blockDiagonal' M).submatrix (OwfCommit.NativeResponseSectors.coordinate index).symm
      (OwfCommit.NativeResponseSectors.coordinate index).symm * historyInsertion index i =
        historyInsertion index i * M i := by
  ext a j : 1
  rw [historyInsertion, OwfCommit.NativeResponseSectors.multiply_insert]
  obtain ⟨⟨k,x⟩, rfl⟩ := (OwfCommit.NativeResponseSectors.coordinate index).surjective a
  change blockDiagonal' M ((OwfCommit.NativeResponseSectors.coordinate index).symm
    (OwfCommit.NativeResponseSectors.coordinate index ⟨k,x⟩)) ((OwfCommit.NativeResponseSectors.coordinate index).symm
    (OwfCommit.NativeResponseSectors.coordinate index ⟨i,j⟩)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases h : k = i
  · subst k
    rw [Matrix.blockDiagonal'_apply_eq]
    exact (OwfCommit.NativeResponseSectors.insert_mul_entry (M i) (historyCoord index i) x j).symm
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    symm
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    rintro ⟨y, hy⟩
    exact h (congrArg Sigma.fst ((OwfCommit.NativeResponseSectors.coordinate index).injective hy)).symm

private theorem gate_intertwines (b : Bool) (i : Fin size) :
    (OwfCommit.NativeResponseSectors.gate index b : Operator _) * historyInsertion index i =
      historyInsertion index i * (responseGate p[i] b : Operator _) := by
  have h := block_intertwines index
    (fun j => (OwfCommit.NativeResponseSectors.localGate index b j : Operator _)) i
  exact h

private theorem adjoint_intertwines {d w : ℕ} (J : Matrix (Fin d) (Fin w) ℂ)
    (G : Matrix.unitaryGroup (Fin d) ℂ) (K : Matrix.unitaryGroup (Fin w) ℂ)
    (h : G.val * J = J * K.val) : G.valᴴ * J = J * K.valᴴ := by
  have unitG : G.valᴴ * G.val = 1 := Unitary.coe_star_mul_self G
  have unitK : K.val * K.valᴴ = 1 := Unitary.coe_mul_star_self K
  calc
    G.valᴴ * J = (G.valᴴ * (J * K.val)) * K.valᴴ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc J, unitK, Matrix.mul_one]
    _ = J * K.valᴴ := by rw [← h, ← Matrix.mul_assoc G.valᴴ, unitG, Matrix.one_mul]

theorem rotation_intertwines (i : Fin size) :
    (Q₀).rotation.val * historyInsertion index i =
      historyInsertion index i * (rotation p[i]).val := by
  change ((OwfCommit.NativeResponseSectors.gate index true).val * star (OwfCommit.NativeResponseSectors.gate index false).val) *
    historyInsertion index i = historyInsertion index i * ((responseGate p[i] true).val *
      star (responseGate p[i] false).val)
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
    adjoint_intertwines _ _ _ (gate_intertwines index false i), ← Matrix.mul_assoc,
    gate_intertwines index true i, Matrix.mul_assoc]

theorem rotation_compressed (i : Fin size) :
    (historyInsertion index i)ᴴ * (Q₀).rotation.val * historyInsertion index i =
      (rotation p[i]).val := by
  rw [Matrix.mul_assoc, rotation_intertwines, ← Matrix.mul_assoc, historyInsertion_gram, Matrix.one_mul]

theorem rotation_with_reference (i : Fin size) {r : ℕ}
    (ρ : Matrix (Fin (workDim p[i]) × Fin r) (Fin (workDim p[i]) × Fin r) ℂ) :
    CHVBranchTransport.embed (CHVBranchTransport.withRef r (Q₀).rotation.val)
        (CHVBranchTransport.embed (CHVBranchTransport.withRef r (historyInsertion index i)) ρ) =
      CHVBranchTransport.embed (CHVBranchTransport.withRef r (historyInsertion index i))
        (CHVBranchTransport.embed (CHVBranchTransport.withRef r (rotation p[i]).val) ρ) := by
  rw [CHVBranchTransport.embed_embed, CHVBranchTransport.embed_embed,
    CHVBranchTransport.ref_intertwine _ _ _ (rotation_intertwines index m i)]

def responseWord (p : Prepared (U.machines.Memory A n) P n) (b : Bool)
    (a : Fin (workDim p)) : Message :=
  if h : a ∈ Set.range (outCoord p b) then ((response U A P n b p).read (Classical.choose h)).word
  else []

private theorem responseWord_output (p : Prepared (U.machines.Memory A n) P n) (b : Bool)
    (a : Fin (response U A P n b p).outDim) :
    responseWord p b (outCoord p b a) = ((response U A P n b p).read a).word := by
  have hit : outCoord p b a ∈ Set.range (outCoord p b) := ⟨a,rfl⟩
  unfold responseWord
  rw [dite_eq_left hit, (outCoord p b).injective (Classical.choose_spec hit)]

theorem word_history (b : Bool) (i : Fin size) (a : Fin (workDim p[i])) :
    OwfCommit.NativeResponseSectors.word index b (historyCoord index i a) = responseWord p[i] b a := by
  by_cases hit : a ∈ Set.range (outCoord p[i] b)
  · obtain ⟨x,rfl⟩ := hit
    exact (OwfCommit.NativeResponseSectors.word_output index b i x).trans (responseWord_output p[i] b x).symm
  · have off : historyCoord index i a ∉ Set.range (OwfCommit.NativeResponseSectors.output index b) := by
      rintro ⟨⟨j,x⟩,hx⟩
      have eq := (OwfCommit.NativeResponseSectors.coordinate index).injective hx
      have he : j = i := congrArg Sigma.fst eq
      subst j
      exact hit ⟨x,(Sigma.mk.inj_iff.mp eq).2.eq⟩
    simp only [OwfCommit.NativeResponseSectors.word,responseWord,dite_eq_right hit,dite_eq_right off]

private def constantLayout {d : ℕ} (p : Prepared (U.machines.Memory A n) P n)
    (w : Fin d → Message) (m : ℕ) : Layout d m where
  vertices _ := p.graph.vertices
  graph _ := p.graph.graph
  transcript _ := p.transcripts
  slot _ s := (edgeOrder p.graph.vertices)[s.val]?
  word := w

def responseLayout (p : Prepared (U.machines.Memory A n) P n) (m : ℕ) (b : Bool) :
    Layout (workDim p) m := constantLayout p (responseWord p b) m

private def oneRow {d m : ℕ} (L : Layout d m) (a : Fin d) : Layout 1 m where
  vertices _ := L.vertices a
  graph _ := L.graph a
  transcript _ := L.transcript a
  slot _ := L.slot a
  word _ := L.word a

private theorem layout_history (b : Bool) (i : Fin size) (a : Fin (workDim p[i])) :
    oneRow ((Q₀).layout b) (historyCoord index i a) = oneRow (responseLayout p[i] m b) a := by
  change constantLayout p[OwfCommit.NativeResponseSectors.tag index (historyCoord index i a)]
    (fun _ => OwfCommit.NativeResponseSectors.word index b (historyCoord index i a)) m =
      constantLayout p[i] (fun _ => responseWord p[i] b a) m
  rw [tag_history, word_history]

theorem packet_history (b : Bool) (i : Fin size) (a : Fin (workDim p[i])) :
    SelectedWire.packet ((Q₀).layout b) (historyCoord index i a) =
      SelectedWire.packet (responseLayout p[i] m b) a :=
  congrArg (fun L : Layout 1 m => SelectedWire.packet L 0) (layout_history index m b i a)

theorem flag_history (b : Bool) (i : Fin size) (a : Fin (workDim p[i])) :
    ((Q₀).layout b).flag P n b (historyCoord index i a) = (responseLayout p[i] m b).flag P n b a :=
  congrArg (fun L : Layout 1 m => L.flag P n b 0) (layout_history index m b i a)

private theorem accepted_labels {d m : ℕ} (Q : Round P n d m) :
    Q.accepted.labels = (Q.layout false).full.labels := rfl

private theorem oneRow_bit {d m : ℕ} (L : Layout d m) (s : Fin m) (a : Fin d) :
    (oneRow L a).full.labels.measuredBit s 0 = L.full.labels.measuredBit s a := by
  simp only [Labels.measuredBit, FullBasis.labels, Layout.full, oneRow]
  cases h : GraphWire.decode (L.vertices a) (L.word a) with
  | none => rfl
  | some r => cases r <;> rfl

theorem bit_history (i : Fin size) (s : Fin m) (a : Fin (workDim p[i])) :
    (Q₀).accepted.labels.measuredBit s (historyCoord index i a) =
      (responseLayout p[i] m false).full.labels.measuredBit s a := by
  rw [accepted_labels]
  simpa only [oneRow_bit] using
    congrArg (fun L : Layout 1 m => L.full.labels.measuredBit s 0) (layout_history index m false i a)

private def verifyLabel {d m : ℕ} (labels : Labels d m) (P : BitProtocol) (n : ℕ)
    (s : Fin m) (a : Fin d) : Bool :=
  P.verify n (labels.transcript s a) (labels.measuredBit s a) (labels.witness s a)

private theorem oneRow_verify {d m : ℕ} (L : Layout d m) (s : Fin m) (a : Fin d) :
    verifyLabel (oneRow L a).full.labels P n s 0 = verifyLabel L.full.labels P n s a := by
  unfold verifyLabel
  rw [oneRow_bit]
  simp only [FullBasis.labels, Layout.full, oneRow]
  cases h : GraphWire.decode (L.vertices a) (L.word a) with
  | none => rfl
  | some r => cases r <;> rfl

theorem coherent_verification_history (i : Fin size) (s : Fin m) (a : Fin (workDim p[i])) :
    P.verify n (((Q₀).accepted.coherent s).transcript (historyCoord index i a))
      (((Q₀).accepted.coherent s).bit (historyCoord index i a))
      (((Q₀).accepted.coherent s).witness (historyCoord index i a)) =
        P.verify n ((responseLayout p[i] m false).full.labels.transcript s a)
          ((responseLayout p[i] m false).full.labels.measuredBit s a)
          ((responseLayout p[i] m false).full.labels.witness s a) := by
  change verifyLabel (Q₀).accepted.labels P n s (historyCoord index i a) =
    verifyLabel (responseLayout p[i] m false).full.labels P n s a
  rw [accepted_labels]
  simpa only [oneRow_verify] using
    congrArg (fun L : Layout 1 m => verifyLabel L.full.labels P n s 0) (layout_history index m false i a)

theorem select_intertwines {d w : ℕ} (f : Fin w ↪ Fin d) (G : Fin d → Bool)
    (J : Fin w → Bool) (h : ∀ a, G (f a) = J a) :
    selectionProjector G * ProverResponseLaw.insert f =
      ProverResponseLaw.insert f * selectionProjector J := by
  ext a j : 1
  rw [selectionProjector, selectionProjector, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases eq : a = f j
  · subst a
    rw [h]
    simp [ProverResponseLaw.insert]
  · simp [ProverResponseLaw.insert,eq]

theorem flag_intertwines (b : Bool) (i : Fin size) :
    selectionProjector (((Q₀).layout b).flag P n b) * historyInsertion index i =
      historyInsertion index i * selectionProjector ((responseLayout p[i] m b).flag P n b) :=
  select_intertwines _ _ _ (flag_history index m b i)

private theorem insert_comp {d w v : ℕ} (f : Fin w ↪ Fin d) (g : Fin v ↪ Fin w) :
    ProverResponseLaw.insert f * ProverResponseLaw.insert g = ProverResponseLaw.insert (g.trans f) := by
  ext a j : 1
  simp [Matrix.mul_apply, ProverResponseLaw.insert, mul_ite]

set_option allowUnsafeReducibility true in
attribute [local reducible] NPResponseRegisters.length NativeResponseSectors.sectors

theorem fullColumns_history (i : Fin size) :
    NPResponsePreparation.fullColumns S₀ i =
      historyInsertion index i * responseColumns p[i] false := by
  rw [historyInsertion, responseColumns, ← Matrix.mul_assoc, insert_comp]
  rfl

/-- The history-local coherent arm first accepts the full reply and then
keeps the specified prefix of measured edge bits. -/
def coherentFilter (p : Prepared (U.machines.Memory A n) P n) {m : ℕ}
    (s : Fin m) (past : Fin s.val → Bool) : Operator (workDim p) :=
  let L := responseLayout p m false
  selectionProjector fun a => (L.flag P n false a && L.full.labels.present s a) &&
    decide ((fun j : Fin s.val => L.full.labels.measuredBit ⟨j.val,j.isLt.trans s.isLt⟩ a) = past)

theorem coherent_intertwines (i : Fin size) (s : Fin m) (past : Fin s.val → Bool) :
    NPGraphPreparation.coherentKraus Q₀ s past * historyInsertion index i =
      historyInsertion index i * coherentFilter p[i] s past := by
  unfold NPGraphPreparation.coherentKraus coherentFilter
  apply select_intertwines
  intro a
  have present := congrArg (fun L : Layout 1 m => L.full.labels.present s 0)
    (layout_history index m false i a)
  have earlier : OwfCommit.NPGraphPreparation.earlier Q₀ s (historyCoord index i a) =
      (fun j : Fin s.val =>
        (responseLayout p[i] m false).full.labels.measuredBit ⟨j.val,j.isLt.trans s.isLt⟩ a) := by
    funext j
    simpa [OwfCommit.NPGraphPreparation.earlier, AcceptedData.stepLabel, j.isLt.trans s.isLt]
      using bit_history index m i ⟨j.val,j.isLt.trans s.isLt⟩ a
  unfold OwfCommit.NPGraphPreparation.eligible
  rw [flag_history, earlier, accepted_labels]
  rw [show ((Q₀).layout false).full.labels.present s (historyCoord index i a) =
    (responseLayout p[i] m false).full.labels.present s a from present]

theorem coherent_columns (i : Fin size) (s : Fin m) (past : Fin s.val → Bool) :
    NPGraphPreparation.coherentKraus Q₀ s past * NPResponsePreparation.fullColumns S₀ i =
      historyInsertion index i * (coherentFilter p[i] s past * responseColumns p[i] false) := by
  rw [fullColumns_history, ← Matrix.mul_assoc, coherent_intertwines, Matrix.mul_assoc]

/-- The recorded arm filters the full reply by the complete measured edge pattern. -/
def recordedFilter (p : Prepared (U.machines.Memory A n) P n) {m : ℕ}
    (pattern : Fin m → Bool) : Operator (workDim p) :=
  let L := responseLayout p m false
  selectionProjector fun a => L.flag P n false a &&
    decide ((fun s => L.full.labels.measuredBit s a) = pattern)

variable (capacity : NPResponseRegisters.Capacity index m) (positive : 0 < m)

local notation "L₀" => (NPResponseRegisters.length index m capacity positive)

theorem recorded_intertwines (i : Fin size) (key : (L₀).registers.blocks.PublicKey) :
    OwfCommit.NPGraphPreparation.recordProjector L₀ key * historyInsertion index i =
      historyInsertion index i * (if key.1 = i then recordedFilter p[i] key.2 else 0) := by
  have pattern (a : Fin (workDim p[i])) :
      RecordedConflict.basisPattern (Q₀).accepted (historyCoord index i a) =
      fun s => (responseLayout p[i] m false).full.labels.measuredBit s a :=
    funext fun s => bit_history index m i s a
  by_cases h : key.1 = i
  · rw [ite_eq_left h]
    unfold OwfCommit.NPGraphPreparation.recordProjector recordedFilter
    apply select_intertwines
    intro a
    have keyEq : (NPResponseRegisters.registers index m capacity).blocks.key
        (historyCoord index i a) = key.1 :=
      (tag_history index i a).trans h.symm
    simp only [OwfCommit.NPGraphPreparation.keyMatch,keyEq,true_and,pattern]
    rw [flag_history index m false i a]
  · rw [ite_eq_right h, ← show selectionProjector (fun _ : Fin (workDim p[i]) => false) = 0 by
      simp [selectionProjector]]
    unfold OwfCommit.NPGraphPreparation.recordProjector
    apply select_intertwines
    intro a
    have keyNe : (NPResponseRegisters.registers index m capacity).blocks.key
        (historyCoord index i a) ≠ key.1 :=
      fun eq => h (eq.symm.trans (tag_history index i a))
    simp [OwfCommit.NPGraphPreparation.keyMatch,keyNe]

theorem recorded_columns (i : Fin size) (key : (L₀).registers.blocks.PublicKey) :
    OwfCommit.NPGraphPreparation.recordProjector L₀ key * NPResponsePreparation.fullColumns S₀ i =
      historyInsertion index i *
        ((if key.1 = i then recordedFilter p[i] key.2 else 0) * responseColumns p[i] false) := by
  rw [fullColumns_history, ← Matrix.mul_assoc, recorded_intertwines, Matrix.mul_assoc]

theorem recorded_cycle_columns (i : Fin size) (key : (L₀).registers.blocks.PublicKey) :
    (Q₀).rotation.val *
      (OwfCommit.NPGraphPreparation.recordProjector L₀ key * NPResponsePreparation.fullColumns S₀ i) =
      historyInsertion index i * ((rotation p[i]).val *
        ((if key.1 = i then recordedFilter p[i] key.2 else 0) * responseColumns p[i] false)) := by
  rw [recorded_columns, ← Matrix.mul_assoc, rotation_intertwines, Matrix.mul_assoc]

/-- The verification effect for the cycle response, viewed in the full-response coordinates. -/
def cycleEffect (p : Prepared (U.machines.Memory A n) P n) (m : ℕ) : Operator (workDim p) :=
  (rotation p).valᴴ * selectionProjector ((responseLayout p m true).flag P n true) * (rotation p).val

theorem cycleEffect_intertwines (i : Fin size) :
    (Q₀).projector true * historyInsertion index i = historyInsertion index i * cycleEffect p[i] m := by
  change ((Q₀).rotation.valᴴ * selectionProjector (((Q₀).layout true).flag P n true) * (Q₀).rotation.val) *
    historyInsertion index i = _
  have adjoint := adjoint_intertwines (historyInsertion index i) (Q₀).rotation (rotation p[i])
    (rotation_intertwines index m i)
  unfold cycleEffect
  simp only [Matrix.mul_assoc]
  rw [rotation_intertwines, ← Matrix.mul_assoc (selectionProjector _) (historyInsertion index i),
    flag_intertwines, Matrix.mul_assoc, ← Matrix.mul_assoc (Q₀).rotation.valᴴ (historyInsertion index i),
    adjoint, Matrix.mul_assoc]

theorem cycleEffect_probability (i : Fin size) (ρ : Operator (workDim p[i])) :
    ((Q₀).projector true * CHVBranchTransport.embed (historyInsertion index i) ρ).trace.re =
      (cycleEffect p[i] m * ρ).trace.re := by
  let J := historyInsertion index i
  let E := (Q₀).projector true
  let e := cycleEffect p[i] m
  change (E * (J * ρ * Jᴴ)).trace.re = (e * ρ).trace.re
  have h : E * (J * ρ * Jᴴ) = J * (e * ρ) * Jᴴ := by
    rw [← Matrix.mul_assoc E, ← Matrix.mul_assoc E, cycleEffect_intertwines index m i,
      Matrix.mul_assoc J]
  rw [h, Matrix.trace_mul_cycle, show Jᴴ * J = 1 from historyInsertion_gram index i, Matrix.one_mul]

section Live

variable (U) (A) (P) (n)

local notation "live[" x "," G "," j "," t "," c "," σ "]" =>
  (Prepared.live x G j t ⟨_,c,σ⟩ : Prepared (U.machines.Memory A n) P n)

/-- The circuit and output labels for a live history have no dependence on its posterior
state. The state enters only as the input to the rectangular preparation. -/
theorem live_state_independent (x : Message) (G : GraphInstance) (j : ℕ)
    (t : Commitments G.vertices) {d : ℕ} (c : U.Control A n) (σ τ : State d)
    (m : ℕ) (b : Bool) :
    responseColumns live[x,G,j,t,c,σ] b = responseColumns live[x,G,j,t,c,τ] b ∧
    rotation live[x,G,j,t,c,σ] = rotation live[x,G,j,t,c,τ] ∧
      responseLayout live[x,G,j,t,c,σ] m b = responseLayout live[x,G,j,t,c,τ] m b := by
  refine ⟨rfl,rfl,?_⟩
  have eq : responseWord live[x,G,j,t,c,σ] b = responseWord live[x,G,j,t,c,τ] b := by
    funext a
    by_cases hit : a ∈ Set.range (outCoord live[x,G,j,t,c,σ] b)
    · obtain ⟨u,rfl⟩ := hit
      rw [responseWord_output]
      change _ = responseWord live[x,G,j,t,c,τ] b (outCoord live[x,G,j,t,c,τ] b u)
      rw [responseWord_output]
      simp only [Response.read, Response.packet, response, Prepared.graph, Prepared.transcripts]
      cases h : ((InstrumentDilation.coordinate
        (OwfCommit.ProverResponseLaw.eraseControl ((U.circuits A P n x G d).answer j t b c)).instrument).symm u).2 <;>
        rfl
    · have miss : a ∉ Set.range (outCoord live[x,G,j,t,c,τ] b) := hit
      simp only [responseWord,dite_eq_right hit,dite_eq_right miss]
  unfold responseLayout constantLayout
  rw [eq]
  simp only [Prepared.graph,Prepared.transcripts]
  rfl

end Live

end

end OwfCommit.NPLocalResponse
