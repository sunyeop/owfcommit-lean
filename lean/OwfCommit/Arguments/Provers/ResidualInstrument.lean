import OwfCommit.Arguments.Provers.ResponseLeaf

/-! Complete the opening preparation with explicit failure branches.
They occupy an orthogonal reject sector, so both opening scores use
exactly the original live preparation. -/
namespace OwfCommit.NPResidualInstrument

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments ProverResponseLaw
open HamiltonianProtocol ArgumentReduction ResponseMeasurement EdgeDephasing
open NPOpeningAttack NPLocalResponse
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 1600

open private OwfCommit.NPOpeningAttack.Preparation.outputIndex
  OwfCommit.NPOpeningAttack.Preparation.liveIndex OwfCommit.NPOpeningAttack.Preparation.channel_entry
  OwfCommit.NPOpeningAttack.Preparation.readout OwfCommit.NPOpeningAttack.Preparation.readout_effect
  OwfCommit.NPOpeningAttack.Preparation.padded_trace from OwfCommit.Arguments.Provers.OpeningAttack
open private OwfCommit.NPOpeningAttack.mask from OwfCommit.Arguments.Provers.OpeningAttack
open private OwfCommit.NativeResponseSectors.insert_gram OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.SourceStopExecution.Quantum.projector from OwfCommit.Recording.SourceStopExecution
open private OwfCommit.NPGraphPreparation.projector_selfAdjoint
  OwfCommit.NPGraphPreparation.projector_square OwfCommit.NPGraphPreparation.scaled_gram
  OwfCommit.NPGraphPreparation.armWeight OwfCommit.NPGraphPreparation.arm_nonneg
  from OwfCommit.Arguments.Provers.GraphPreparation
open private OwfCommit.NPResponseLeaf.partition OwfCommit.NPResponseLeaf.filter_gram
  OwfCommit.NPResponseLeaf.recorded_gram OwfCommit.NPResponseLeaf.edgeAt
  OwfCommit.NPResponseLeaf.recordedAt OwfCommit.NPResponseLeaf.rawRank
  OwfCommit.NPResponseLeaf.raw OwfCommit.NPResponseLeaf.Outcomes
  OwfCommit.NPResponseLeaf.columns OwfCommit.NPResponseLeaf.columns_gram
  OwfCommit.NPResponseLeaf.weights_sum from OwfCommit.Arguments.Provers.ResponseLeaf

variable {d e : ℕ}

/-- A factorization of the missing Gram operator into the Kraus maps
of the actual failure outcomes. -/
structure Failure (K : Preparation d e) where
  workspace : ℕ
  rank : ℕ
  kraus : Fin rank → Matrix (Fin workspace) (Fin d) ℂ
  gram : (∑ a, (kraus a)ᴴ * kraus a) = 1 - ∑ a, (K.kraus a)ᴴ * K.kraus a

private def left (e w : ℕ) : Fin e ↪ Fin (e + w) :=
  ⟨fun a => finSumFinEquiv (.inl a), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩

private def right (e w : ℕ) : Fin w ↪ Fin (e + w) :=
  ⟨fun a => finSumFinEquiv (.inr a), fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)⟩

private theorem place_gram {w n : ℕ} (j : Fin w ↪ Fin n) (A : Matrix (Fin w) (Fin d) ℂ) :
    (ProverResponseLaw.insert j * A)ᴴ * (ProverResponseLaw.insert j * A) = Aᴴ * A := by
  calc
    _ = Aᴴ * ((ProverResponseLaw.insert j)ᴴ * ProverResponseLaw.insert j) * A := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [OwfCommit.NativeResponseSectors.insert_gram,Matrix.mul_one]

variable {K : Preparation d e} (F : Failure K)

private def Failure.tagged :
    Fin K.rank ⊕ Fin F.rank → Matrix (Fin (e + F.workspace)) (Fin d) ℂ
  | .inl a => ProverResponseLaw.insert (left e F.workspace) * K.kraus a
  | .inr a => ProverResponseLaw.insert (right e F.workspace) * F.kraus a

/-- Keep each original success Kraus map and route every supplied
failure Kraus map into the reject sector. -/
def Failure.channel : OutputChannel.Channel d (e + F.workspace) where
  rank := K.rank + F.rank
  kraus := F.tagged ∘ finSumFinEquiv.symm
  complete := by
    change (∑ a : Fin (K.rank + F.rank), (F.tagged (finSumFinEquiv.symm a))ᴴ *
        F.tagged (finSumFinEquiv.symm a)) = 1
    rw [finSumFinEquiv.symm.sum_comp (fun a => (F.tagged a)ᴴ * F.tagged a),Fintype.sum_sum_type]
    simp only [Failure.tagged,place_gram,F.gram]
    abel

private theorem placed_entry {w n : ℕ} (j : Fin w ↪ Fin n) (A : Matrix (Fin w) (Fin d) ℂ)
    (ρ : Operator d) (a b : Fin w) :
    (ProverResponseLaw.insert j * A * ρ * (ProverResponseLaw.insert j * A)ᴴ) (j a) (j b) =
      (A * ρ * Aᴴ) a b := by
  let E := ProverResponseLaw.insert j
  have column (M : Matrix (Fin n) (Fin w) ℂ) (i : Fin n) : (M * Eᴴ) i (j b) = M i b := by
    simp [E,Matrix.mul_apply,ProverResponseLaw.insert,Matrix.conjTranspose_apply,j.injective.eq_iff,mul_ite]
  calc
    _ = (E * (A * ρ * Aᴴ) * Eᴴ) (j a) (j b) := by simp only [E,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [column]; exact OwfCommit.NativeResponseSectors.insert_mul_entry _ _ _ _

private theorem reject_entry (ρ : Operator d) (a b : Fin e) (k : Fin F.rank) :
    (F.tagged (.inr k) * ρ * (F.tagged (.inr k))ᴴ) (left e F.workspace a) (left e F.workspace b) = 0 := by
  have off : left e F.workspace a ∉ Set.range (right e F.workspace) := by
    rintro ⟨j,h⟩
    have bad : (Sum.inr j : Fin e ⊕ Fin F.workspace) = Sum.inl a := finSumFinEquiv.injective h
    cases bad
  change (ProverResponseLaw.insert (right e F.workspace) * F.kraus k * ρ *
    (ProverResponseLaw.insert (right e F.workspace) * F.kraus k)ᴴ) _ _ = _
  simp only [Matrix.mul_assoc]
  exact OwfCommit.NativeResponseSectors.insert_mul_outside _ _ _ _ off

theorem Failure.live_entry (ρ : Operator d) (a b : Fin e) :
    F.channel.apply ρ (left e F.workspace a) (left e F.workspace b) = K.apply ρ a b := by
  unfold OutputChannel.Channel.apply
  change (∑ i : Fin (K.rank + F.rank), F.tagged (finSumFinEquiv.symm i) * ρ *
      (F.tagged (finSumFinEquiv.symm i))ᴴ) (left e F.workspace a) (left e F.workspace b) = _
  rw [finSumFinEquiv.symm.sum_comp (fun i => F.tagged i * ρ * (F.tagged i)ᴴ),
    Fintype.sum_sum_type,Matrix.add_apply,Matrix.sum_apply,Matrix.sum_apply]
  simp only [reject_entry,Finset.sum_const_zero,add_zero]
  unfold Preparation.apply
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ => placed_entry _ _ ρ a b

section Score

local notation "outAxis" => OwfCommit.NPOpeningAttack.Preparation.outputIndex

private def masked (S : OpeningTest) (P : BitProtocol) (n : ℕ) (t : Transcript) (b : Bool)
    {w : ℕ} (σ : Operator (S.dim + w)) : Operator (S.dim + w) := fun i j =>
  let bit a := Sum.elim S.bit (fun _ => false) (outAxis S.dim w a)
  let witness a := Sum.elim S.witness (fun _ => []) (outAxis S.dim w a)
  if P.verify n t (bit i) (witness i) && P.verify n t (bit j) (witness j) &&
    (!b || (bit i == bit j)) then σ i j else 0

/-- The verifier uses the same two opening labels and continuation
instrument as the installed test. The additional sector always rejects. -/
def channelScore {w : ℕ} (S : OpeningTest) (P : BitProtocol) (n : ℕ) (t : Transcript)
    (b : Bool) (B : OutputChannel.Channel d (S.dim + w)) (ρ : Operator d) : ℝ :=
  (readEffect (OwfCommit.NPOpeningAttack.Preparation.readout (d := w)
    S.effect S.effect_pos S.effect_le_one) true * masked S P n t b (B.apply ρ)).trace.re

private theorem score_from_live {w : ℕ} {S : OpeningTest} (P : BitProtocol) (n : ℕ)
    (t : Transcript) (b : Bool) (B : OutputChannel.Channel d (S.dim + w)) (ρ : Operator d)
    (σ : Operator S.dim) (entries : ∀ i j, B.apply ρ (left S.dim w i) (left S.dim w j) = σ i j) :
    channelScore S P n t b B ρ = (S.effect * OwfCommit.NPOpeningAttack.mask S P n b t σ).trace.re := by
  unfold channelScore
  rw [OwfCommit.NPOpeningAttack.Preparation.readout_effect,
    OwfCommit.NPOpeningAttack.Preparation.padded_trace]
  have live : (masked S P n t b (B.apply ρ)).submatrix
      (OwfCommit.NPOpeningAttack.Preparation.liveIndex S.dim w)
      (OwfCommit.NPOpeningAttack.Preparation.liveIndex S.dim w) =
        OwfCommit.NPOpeningAttack.mask S P n b t σ := by
    ext i j : 1
    change masked S P n t b (B.apply ρ) (left S.dim w i) (left S.dim w j) = _
    have index (a : Fin S.dim) : outAxis S.dim w (left S.dim w a) = Sum.inl a :=
      (outAxis S.dim w).apply_symm_apply _
    simp only [masked,index,Sum.elim_inl,entries,OwfCommit.NPOpeningAttack.mask]
  rw [live]

/-- Both verified opening scores agree with the original completion on
every input matrix and actual receiver transcript. -/
theorem Failure.score_eq {S : OpeningTest} {K : Preparation d S.dim} (F : Failure K)
    (P : BitProtocol) (n : ℕ) (t : Transcript) (b : Bool) (ρ : Operator d) :
    channelScore S P n t b F.channel ρ = channelScore S P n t b K.channel ρ := by
  rw [score_from_live P n t b F.channel ρ (K.apply ρ) (F.live_entry ρ)]
  exact (score_from_live P n t b K.channel ρ (K.apply ρ)
    (OwfCommit.NPOpeningAttack.Preparation.channel_entry K ρ)).symm

end Score

section Leaf

variable {R : Relation} {U : Family R} {A : U.Program} {P : BitProtocol} {n : ℕ}

local notation "Prepared₀" => Prepared (U.machines.Memory A n) P n
local notation "raw" => OwfCommit.NPResponseLeaf.raw
local notation "rawRank" => OwfCommit.NPResponseLeaf.rawRank
local notation "edgeAt" => OwfCommit.NPResponseLeaf.edgeAt
local notation "weight" => OwfCommit.NPGraphPreparation.armWeight

def coherentKeep (p : Prepared₀) {m : ℕ} (s : Fin m) (a : Fin (workDim p)) : Bool :=
  let L := responseLayout p m false
  L.flag P n false a && L.full.labels.present s a

def recordedKeep (p : Prepared₀) {m : ℕ} (s : Fin m) (edge : Option (Edge p.graph.vertices))
    (a : Fin (workDim p)) : Bool :=
  let L := responseLayout p m false
  edge.isSome && (L.flag P n false a && !(L.full.labels.measuredBit s a))

private theorem coherent_gram (p : Prepared₀) {m : ℕ} (s : Fin m) :
    ∑ past, (NPResponseLeaf.coherentColumns p s past)ᴴ * NPResponseLeaf.coherentColumns p s past =
      (responseColumns p false)ᴴ * selectionProjector (coherentKeep p s) * responseColumns p false := by
  let V := responseColumns p false
  let read (a : Fin (workDim p)) (j : Fin s.val) :=
    (responseLayout p m false).full.labels.measuredBit ⟨j.val,j.isLt.trans s.isLt⟩ a
  have each (past : Fin s.val → Bool) :
      (NPResponseLeaf.coherentColumns p s past)ᴴ * NPResponseLeaf.coherentColumns p s past =
        Vᴴ * selectionProjector (fun a => coherentKeep p s a && decide (read a = past)) * V :=
    OwfCommit.NPResponseLeaf.filter_gram V _
  have partition := OwfCommit.NPResponseLeaf.partition read (coherentKeep p s) (fun _ => true)
  simp only [ite_true,Bool.and_true] at partition
  rw [Finset.sum_congr rfl (fun past _ => each past),← Matrix.sum_mul,← Matrix.mul_sum,partition]

private theorem recorded_gram (p : Prepared₀) {m : ℕ} (s : Fin m) (edge : Option (Edge p.graph.vertices)) :
    ∑ pat, (OwfCommit.NPResponseLeaf.recordedAt p s pat edge)ᴴ *
        OwfCommit.NPResponseLeaf.recordedAt p s pat edge =
      (responseColumns p false)ᴴ * selectionProjector (recordedKeep p s edge) * responseColumns p false := by
  cases edge with
  | none =>
    simp [OwfCommit.NPResponseLeaf.recordedAt,recordedKeep,selectionProjector]
  | some edge =>
    let L := responseLayout p m false
    let V := responseColumns p false
    let read (a : Fin (workDim p)) (t : Fin m) := L.full.labels.measuredBit t a
    let keep := L.flag P n false
    have each (pat : Fin m → Bool) :
        (OwfCommit.NPResponseLeaf.recordedAt p s pat (some edge))ᴴ *
          OwfCommit.NPResponseLeaf.recordedAt p s pat (some edge) =
          Vᴴ * (if !(pat s) then NPLocalResponse.recordedFilter p pat else 0) * V := by
      cases h : pat s with
      | false =>
        simpa only [OwfCommit.NPResponseLeaf.recordedAt,h,ite_true,Bool.not_false,V] using
          OwfCommit.NPResponseLeaf.recorded_gram p edge pat
      | true =>
        simp only [OwfCommit.NPResponseLeaf.recordedAt,h,Bool.true_eq_false,Bool.false_eq_true,
          Bool.not_true,ite_false,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul]
    have partition := OwfCommit.NPResponseLeaf.partition read keep (fun (pat : Fin m → Bool) => !(pat s))
    rw [Finset.sum_congr rfl (fun pat _ => each pat),← Matrix.sum_mul,← Matrix.mul_sum]
    change Vᴴ * (∑ pat : Fin m → Bool, if !(pat s) then
      selectionProjector (fun a => keep a && decide (read a = pat)) else 0) * V = _
    rw [partition]
    rfl

def armKeep (p : Prepared₀) {m : ℕ} (s : Fin m) : Bool → Fin (workDim p) → Bool
  | false => coherentKeep p s
  | true => recordedKeep p s (edgeAt p s)

private theorem arm_gram (p : Prepared₀) {m : ℕ} (s : Fin m) (b : Bool) :
    ∑ k : Fin (rawRank s b), (raw p s b k)ᴴ * raw p s b k =
      (responseColumns p false)ᴴ * selectionProjector (armKeep p s b) * responseColumns p false := by
  cases b
  · change (∑ k : Fin (Fintype.card (Fin s.val → Bool)),
        (NPResponseLeaf.coherentColumns p s ((Fintype.equivFin _).symm k))ᴴ *
          NPResponseLeaf.coherentColumns p s ((Fintype.equivFin _).symm k)) = _
    rw [(Fintype.equivFin (Fin s.val → Bool)).symm.sum_comp
      (fun past => (NPResponseLeaf.coherentColumns p s past)ᴴ * NPResponseLeaf.coherentColumns p s past)]
    exact coherent_gram p s
  · change (∑ k : Fin (Fintype.card (Fin m → Bool)),
        (OwfCommit.NPResponseLeaf.recordedAt p s ((Fintype.equivFin _).symm k) (edgeAt p s))ᴴ *
          OwfCommit.NPResponseLeaf.recordedAt p s ((Fintype.equivFin _).symm k) (edgeAt p s)) = _
    rw [(Fintype.equivFin (Fin m → Bool)).symm.sum_comp
      (fun pat => (OwfCommit.NPResponseLeaf.recordedAt p s pat (edgeAt p s))ᴴ *
        OwfCommit.NPResponseLeaf.recordedAt p s pat (edgeAt p s))]
    exact recorded_gram p s (edgeAt p s)

private theorem leaf_gram (p : Prepared₀) {m : ℕ} (s : Fin m) :
    ∑ k, ((NPResponseLeaf.preparation p s).kraus k)ᴴ * (NPResponseLeaf.preparation p s).kraus k =
      ∑ b, weight b • ((responseColumns p false)ᴴ * selectionProjector (armKeep p s b) *
        responseColumns p false) := by
  let ι := OwfCommit.NPResponseLeaf.Outcomes s
  let M := OwfCommit.NPResponseLeaf.columns p s
  change (∑ a : Fin (Fintype.card ι), (M ((Fintype.equivFin ι).symm a))ᴴ *
    M ((Fintype.equivFin ι).symm a)) = _
  rw [(Fintype.equivFin ι).symm.sum_comp (fun a => (M a)ᴴ * M a),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ k : Fin (rawRank s b), (M ⟨b,k⟩)ᴴ * M ⟨b,k⟩) = _
  rw [Finset.sum_congr rfl (fun k _ => OwfCommit.NPResponseLeaf.columns_gram p s b k),
    ← Finset.smul_sum,arm_gram]

private theorem complement_pullback {w : ℕ} (V : Matrix (Fin w) (Fin d) ℂ)
    (iso : Vᴴ * V = 1) (keep : Fin w → Bool) :
    ((1 - selectionProjector keep) * V)ᴴ * ((1 - selectionProjector keep) * V) =
      1 - Vᴴ * selectionProjector keep * V := by
  let E := selectionProjector keep
  have star : (1 - E)ᴴ = 1 - E := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,OwfCommit.NPGraphPreparation.projector_selfAdjoint]
  have idem : (1 - E) * (1 - E) = 1 - E := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      OwfCommit.NPGraphPreparation.projector_square,sub_self,sub_zero]
  change ((1 - E) * V)ᴴ * ((1 - E) * V) = 1 - Vᴴ * E * V
  calc
    _ = Vᴴ * ((1 - E)ᴴ * (1 - E)) * V := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [star,idem,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,iso]

/-- A failure applies the same response isometry and tests the complementary
basis predicate of the sampled arm. It retains no live opening label. -/
def leafFailureKraus (p : Prepared₀) {m : ℕ} (s : Fin m) (b : Bool) :
    Matrix (Fin (workDim p)) (Fin p.quantum.1) ℂ :=
  Real.sqrt (weight b) • ((1 - selectionProjector (armKeep p s b)) * responseColumns p false)

/-- The reject Kraus map uses the false outcome of the same coarse
measurement that checks whether this arm can submit its opening. -/
theorem leafFailure_measured (p : Prepared₀) {m : ℕ} (s : Fin m) (b : Bool) (k : Fin 1) :
    leafFailureKraus p s b = Real.sqrt (weight b) •
      ((SourceStopExecution.Quantum.measure (armKeep p s b)).kraus false k * responseColumns p false) := by
  let keep := armKeep p s b
  have reject : OwfCommit.SourceStopExecution.Quantum.projector keep false = 1 - selectionProjector keep := by
    rw [OwfCommit.SourceStopExecution.Quantum.projector,selectionProjector,← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    congr 1
    funext a
    cases keep a <;> simp
  change Real.sqrt (weight b) • ((1 - selectionProjector keep) * responseColumns p false) =
    Real.sqrt (weight b) • (OwfCommit.SourceStopExecution.Quantum.projector keep false * responseColumns p false)
  rw [reject]

private theorem leafFailure_gram (p : Prepared₀) {m : ℕ} (s : Fin m) (b : Bool) :
    (leafFailureKraus p s b)ᴴ * leafFailureKraus p s b =
      weight b • (1 - (responseColumns p false)ᴴ * selectionProjector (armKeep p s b) *
        responseColumns p false) := by
  rw [leafFailureKraus,OwfCommit.NPGraphPreparation.scaled_gram,← pow_two,
    Real.sq_sqrt (OwfCommit.NPGraphPreparation.arm_nonneg b),
    complement_pullback _ (responseColumns_gram p false)]

def leafFailure (p : Prepared₀) {m : ℕ} (s : Fin m) :
    Failure (NPResponseLeaf.preparation p s) where
  workspace := workDim p
  rank := Fintype.card Bool
  kraus k := leafFailureKraus p s ((Fintype.equivFin Bool).symm k)
  gram := by
    rw [(Fintype.equivFin Bool).symm.sum_comp (fun b => (leafFailureKraus p s b)ᴴ * leafFailureKraus p s b),
      leaf_gram]
    simp only [leafFailure_gram,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
      OwfCommit.NPResponseLeaf.weights_sum,one_smul]

/-- Each actual leaf has a completion using its original failure
predicates and both of its prescribed arm probabilities. -/
def leafChannel (p : Prepared₀) {m : ℕ} (s : Fin m) :
    OutputChannel.Channel p.quantum.1 ((NPResponseLeaf.labels p s).dim + workDim p) :=
  (leafFailure p s).channel

theorem leaf_score (p : Prepared₀) {m : ℕ} (s : Fin m) (t : Transcript)
    (b : Bool) (ρ : Operator p.quantum.1) :
    channelScore (NPResponseLeaf.labels p s) P n t b (leafChannel p s) ρ =
      channelScore (NPResponseLeaf.labels p s) P n t b (NPResponseLeaf.preparation p s).channel ρ :=
  (leafFailure p s).score_eq P n t b ρ

end Leaf

end
end OwfCommit.NPResidualInstrument
