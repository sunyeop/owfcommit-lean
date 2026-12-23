import V19NPGraphPreparation
import V19NPResponsePreparation
import V19NPSelectedWire
import V19PublicTheorem

/-! A rejected prepared prefix contributes zero in each individual
canonical graph preparation Kraus branch. -/
namespace OwfCommit.V19NPScreenedFactors

open Matrix HamiltonianProtocol EdgeDephasing ResponseMeasurement
open ProverResponseLaw ProverInstruments ArgumentReduction CircuitSoundness
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 1600

set_option allowUnsafeReducibility true in
attribute [local reducible] V19NPResponseRegisters.length NativeResponseSectors.sectors

open private OwfCommit.V19NPGraphPreparation.Choice OwfCommit.V19NPGraphPreparation.branchKraus
  OwfCommit.V19NPGraphPreparation.eligible OwfCommit.V19NPGraphPreparation.earlier
  OwfCommit.V19NPGraphPreparation.recordProjector OwfCommit.V19NPGraphPreparation.keyMatch
  OwfCommit.V19NPGraphPreparation.extractBasis OwfCommit.V19NPGraphPreparation.edgeKraus
  OwfCommit.V19NPGraphPreparation.EdgeChoice from V19NPGraphPreparation
open private OwfCommit.NativeResponseSectors.tag OwfCommit.NativeResponseSectors.tag_output from NativeResponseSectors

abbrev Choice {P : BitProtocol} {n m : ℕ} (L : Length P n m) :=
  OwfCommit.V19NPGraphPreparation.Choice L

private theorem select_insert_zero {a b : ℕ} (E : Fin a ↪ Fin b) (p : Fin b → Bool)
    (off : ∀ j, p (E j) = false) :
    selectionProjector p * ProverResponseLaw.insert E = 0 := by
  ext i j : 1
  rw [selectionProjector,Matrix.diagonal_mul]
  by_cases same : i = E j
  · subst i
    simp [off]
  · simp [ProverResponseLaw.insert,same]

section Stop

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {n size : ℕ} {base : BitProtocol} (valid : PublicStop.Rule)

local notation "P" => valid.protocol base
local notation "Mem" => U.machines.Memory A n
local notation "Prepared₀" => Prepared Mem P n

private theorem screen_cases (p : Prepared₀) (slot : ℕ)
    (rejected : V19NPSelectedWire.screen U A P n valid slot p = none) :
    (∃ G, p = .abort G) ∨
      (edgeOrder p.graph.vertices)[slot]? = none ∨
      (∃ e, (edgeOrder p.graph.vertices)[slot]? = some e ∧ valid.valid n (p.transcripts e) = false) := by
  have liveOrAbort : (∃ G, p = .abort G) ∨
      V19NPSelectedWire.screen U A P n valid slot p =
        ((edgeOrder p.graph.vertices)[slot]?).bind
          (fun e => if valid.valid n (p.transcripts e) then some p else none) := by
    cases p with
    | abort G => exact Or.inl ⟨G,rfl⟩
    | fallback _ _ _ _ => exact Or.inr rfl
    | live _ _ _ _ _ => exact Or.inr rfl
  rcases liveOrAbort with abort | live
  · exact Or.inl abort
  · right
    rw [live] at rejected
    cases hit : (edgeOrder p.graph.vertices)[slot]? with
    | none => exact Or.inl rfl
    | some e =>
      right
      refine ⟨e,rfl,?_⟩
      cases passed : valid.valid n (p.transcripts e) with
      | false => rfl
      | true => simp only [hit,Option.bind_some,passed,ite_true,reduceCtorEq] at rejected

variable (index : Fin size ≃ (before U D A (valid.protocol base) n).support) (m : ℕ)

local notation "Q₀" => NativeResponseSectors.round index m
local notation "S₀" => NativeResponseSectors.sectors index m
local notation "tag₀" => OwfCommit.NativeResponseSectors.tag index
local notation "basis₀" => (NativeResponseSectors.round index m).layout false
local notation "out₀" => fun i => component ((NativeResponseSectors.sectors index m).output false) i
local notation "Response₀" => fun i => response U A P n false (index i).val

private theorem output_tag (i : Fin size) (j : Fin (Response₀ i).outDim) :
    tag₀ (out₀ i j) = i :=
  OwfCommit.NativeResponseSectors.tag_output index false i j

private theorem present_at (i : Fin size) (j : Fin (Response₀ i).outDim) (s : Fin m) :
    (Q₀).accepted.labels.present s (out₀ i j) =
      ((edgeOrder (index i).val.graph.vertices)[s.val]?).isSome := by
  change ((edgeOrder (index (tag₀ (out₀ i j))).val.graph.vertices)[s.val]?).isSome = _
  rw [output_tag valid index m i j]

private theorem transcript_at (i : Fin size) (j : Fin (Response₀ i).outDim) (s : Fin m)
    (e : Edge (index i).val.graph.vertices) (hit : (edgeOrder (index i).val.graph.vertices)[s.val]? = some e) :
    (Q₀).accepted.labels.transcript s (out₀ i j) = (index i).val.transcripts e := by
  change (((edgeOrder (index (tag₀ (out₀ i j))).val.graph.vertices)[s.val]?).map
    (index (tag₀ (out₀ i j))).val.transcripts).getD [] = _
  rw [output_tag valid index m i j,hit]
  rfl

private theorem invalid_flag (i : Fin size) (j : Fin (Response₀ i).outDim) (s : Fin m)
    (e : Edge (index i).val.graph.vertices) (hit : (edgeOrder (index i).val.graph.vertices)[s.val]? = some e)
    (invalid : valid.valid n ((index i).val.transcripts e) = false) :
    (basis₀).flag P n false (out₀ i j) = false := by
  apply Bool.eq_false_iff.mpr
  intro flag
  have present : (Q₀).accepted.labels.present s (out₀ i j) = true := by
    rw [present_at valid index m i j s,hit]
    rfl
  have opening := (basis₀).full.local_valid P n s (out₀ i j) ((basis₀).full_valid P n _ flag) present
  change (P).verify n ((Q₀).accepted.labels.transcript s (out₀ i j)) _ _ = true at opening
  rw [transcript_at valid index m i j s e hit] at opening
  have reject (b : Bool) (w : Message) : (P).verify n ((index i).val.transcripts e) b w = false := by
    change (valid.valid n ((index i).val.transcripts e) && _) = false
    rw [invalid,Bool.false_and]
  rw [reject] at opening
  exact Bool.noConfusion opening

private theorem read_abort_word (p : Prepared₀) (G : GraphInstance) (abort : p = .abort G)
    (j : Fin (response U A P n false p).outDim) :
    ((response U A P n false p).read j).word = [] := by
  subst p
  unfold Response.read
  split <;> rfl

private theorem abort_flag (i : Fin size) (G : GraphInstance) (abort : (index i).val = .abort G)
    (j : Fin (Response₀ i).outDim) : (basis₀).flag P n false (out₀ i j) = false := by
  have word := congrArg SelectedWire.Packet.word (V19NPResponseRegisters.packet_response index m false i j)
  change (basis₀).word (out₀ i j) = ((Response₀ i).read j).word at word
  rw [Layout.flag,word,read_abort_word valid (index i).val G abort j]
  rfl

variable (capacity : V19NPResponseRegisters.Capacity index m) (positive : 0 < m)
local notation "L₀" => V19NPResponseRegisters.length index m capacity positive
local notation "recKey" => (V19NPResponseRegisters.length index m capacity positive).registers.blocks.publicIndex

private theorem coherent_insert (s : Fin m) (i : Fin size) (past : Fin s.val → Bool)
    (off : ∀ j : Fin (Response₀ i).outDim,
      (basis₀).flag P n false (out₀ i j) = false ∨ (Q₀).accepted.labels.present s (out₀ i j) = false) :
    V19NPGraphPreparation.coherentKraus (Q₀) s past * ProverResponseLaw.insert (out₀ i) = 0 := by
  unfold V19NPGraphPreparation.coherentKraus
  apply select_insert_zero
  intro j
  rcases off j with bad | bad
  · simp [OwfCommit.V19NPGraphPreparation.eligible,bad]
  · simp [OwfCommit.V19NPGraphPreparation.eligible,bad]

private theorem recorded_insert (s : Fin m) (k : Fin ((L₀).publicRecords s).size) (i : Fin size)
    (off : ∀ j : Fin (Response₀ i).outDim,
      (basis₀).flag P n false (out₀ i j) = false ∨
        OwfCommit.V19NPGraphPreparation.keyMatch L₀ (recKey k) (out₀ i j) = false) :
    V19NPGraphPreparation.recordedKraus L₀ s k * ProverResponseLaw.insert (out₀ i) = 0 := by
  have projected : OwfCommit.V19NPGraphPreparation.recordProjector L₀ (recKey k) * ProverResponseLaw.insert (out₀ i) = 0 := by
    unfold OwfCommit.V19NPGraphPreparation.recordProjector
    apply select_insert_zero
    intro j
    rcases off j with bad | bad
    · change ((basis₀).flag P n false (out₀ i j) && _) = false
      rw [bad,Bool.false_and]
    · rw [bad,Bool.and_false]
  simp only [V19NPGraphPreparation.recordedKraus,Matrix.smul_mul,Matrix.mul_assoc,projected,Matrix.mul_zero,smul_zero]

private theorem recorded_missing (s : Fin m) (k : Fin ((L₀).publicRecords s).size) (i : Fin size)
    (missing : (edgeOrder (index i).val.graph.vertices)[s.val]? = none) :
    V19NPGraphPreparation.recordedKraus L₀ s k * ProverResponseLaw.insert (out₀ i) = 0 := by
  let key := recKey k
  by_cases same : key.1 = i
  · have empty : (((L₀).publicRecords s).program k).dim = 0 := by
      change (V19NPResponseRegisters.program index m s key).dim = 0
      exact V19NPResponseRegisters.program_padded index m s key (by rw [same]; exact missing)
    have noRows : (OwfCommit.V19NPGraphPreparation.extractBasis L₀ s k)ᴴ = 0 := by
      ext j l : 1
      exact (Fin.cast empty j).elim0
    simp only [V19NPGraphPreparation.recordedKraus,noRows,Matrix.mul_zero,Matrix.zero_mul,smul_zero]
  · apply recorded_insert valid index m capacity positive s k i
    intro j
    right
    have tag : (L₀).registers.blocks.key (out₀ i j) = i := output_tag valid index m i j
    change decide ((L₀).registers.blocks.key (out₀ i j) = key.1 ∧ _) = false
    exact decide_eq_false (fun matched => same (matched.1.symm.trans tag))

private theorem branch_insert_zero (c : Choice L₀) (i : Fin size)
    (rejected : V19NPSelectedWire.screen U A P n valid c.1.2.val (index i).val = none) :
    OwfCommit.V19NPGraphPreparation.branchKraus L₀ c.1 c.2 * ProverResponseLaw.insert (out₀ i) = 0 := by
  rcases c with ⟨⟨arm,s⟩,k⟩
  rcases screen_cases valid (index i).val s.val rejected with ⟨G,abort⟩ | (missing | ⟨e,hit,invalid⟩)
  · cases arm
    · change V19NPGraphPreparation.coherentKraus (Q₀) s _ * ProverResponseLaw.insert (out₀ i) = _
      exact coherent_insert valid index m s i _ (fun j => Or.inl (abort_flag valid index m i G abort j))
    · change _ * V19NPGraphPreparation.recordedKraus L₀ s k * ProverResponseLaw.insert (out₀ i) = _
      rw [Matrix.mul_assoc,recorded_insert valid index m capacity positive s k i
        (fun j => Or.inl (abort_flag valid index m i G abort j)),Matrix.mul_zero]
  · cases arm
    · change V19NPGraphPreparation.coherentKraus (Q₀) s _ * ProverResponseLaw.insert (out₀ i) = _
      apply coherent_insert valid index m s i
      intro j
      right
      rw [present_at valid index m i j s,missing]
      rfl
    · change _ * V19NPGraphPreparation.recordedKraus L₀ s k * ProverResponseLaw.insert (out₀ i) = _
      rw [Matrix.mul_assoc,recorded_missing valid index m capacity positive s k i missing,Matrix.mul_zero]
  · cases arm
    · change V19NPGraphPreparation.coherentKraus (Q₀) s _ * ProverResponseLaw.insert (out₀ i) = _
      exact coherent_insert valid index m s i _ (fun j => Or.inl (invalid_flag valid index m i j s e hit invalid))
    · change _ * V19NPGraphPreparation.recordedKraus L₀ s k * ProverResponseLaw.insert (out₀ i) = _
      rw [Matrix.mul_assoc,recorded_insert valid index m capacity positive s k i
        (fun j => Or.inl (invalid_flag valid index m i j s e hit invalid)),Matrix.mul_zero]

private theorem branch_columns_zero (c : Choice L₀) (i : Fin size)
    (rejected : V19NPSelectedWire.screen U A P n valid c.1.2.val (index i).val = none) :
    OwfCommit.V19NPGraphPreparation.branchKraus L₀ c.1 c.2 * V19NPResponsePreparation.fullColumns S₀ i = 0 := by
  rw [V19NPResponsePreparation.fullColumns,← Matrix.mul_assoc,
    branch_insert_zero valid index m capacity positive c i rejected,Matrix.zero_mul]

/-- The fixed arm and slot Kraus map annihilates every retained
response column of a screened-out prepared prefix. -/
theorem kraus_fullColumns_zero (c : Choice L₀) (i : Fin size)
    (rejected : V19NPSelectedWire.screen U A P n valid c.1.2.val (index i).val = none) :
    V19NPGraphPreparation.kraus L₀ c * V19NPResponsePreparation.fullColumns S₀ i = 0 := by
  rw [V19NPGraphPreparation.kraus,Matrix.smul_mul,Matrix.mul_assoc,
    branch_columns_zero valid index m capacity positive c i rejected,Matrix.mul_zero,smul_zero]

/-- The conditional preparation at an externally selected slot obeys
the same column-level rejection in each of its Kraus branches. -/
theorem atEdge_kraus_fullColumns_zero (s : Fin m)
    (k : Fin (V19NPGraphPreparation.atEdge L₀ s).rank) (i : Fin size)
    (rejected : V19NPSelectedWire.screen U A P n valid s.val (index i).val = none) :
    (V19NPGraphPreparation.atEdge L₀ s).kraus k * V19NPResponsePreparation.fullColumns S₀ i = 0 := by
  let c := (Fintype.equivFin (OwfCommit.V19NPGraphPreparation.EdgeChoice L₀ s)).symm k
  change OwfCommit.V19NPGraphPreparation.edgeKraus L₀ s c * V19NPResponsePreparation.fullColumns S₀ i = 0
  have factor := branch_columns_zero valid index m capacity positive ⟨(c.1,s),c.2⟩ i rejected
  rw [OwfCommit.V19NPGraphPreparation.edgeKraus,Matrix.smul_mul,Matrix.mul_assoc,factor,Matrix.mul_zero,smul_zero]

/-- Consequently the entire conditional opening preparation gives zero
on a screened-out path, even for an arbitrary unnormalized input operator. -/
theorem atEdge_apply_zero (s : Fin m) (i : Fin size)
    (rejected : V19NPSelectedWire.screen U A P n valid s.val (index i).val = none)
    (ρ : Operator (Response₀ i).dim) :
    (V19NPGraphPreparation.atEdge L₀ s).apply
      (V19NPResponsePreparation.fullColumns S₀ i * ρ * (V19NPResponsePreparation.fullColumns S₀ i)ᴴ) = 0 := by
  unfold V19NPOpeningAttack.Preparation.apply
  apply Finset.sum_eq_zero
  intro k _
  let C := V19NPResponsePreparation.fullColumns S₀ i
  let B := (V19NPGraphPreparation.atEdge L₀ s).kraus k
  calc
    B * (C * ρ * Cᴴ) * Bᴴ = (B * C) * ρ * Cᴴ * Bᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [atEdge_kraus_fullColumns_zero valid index m capacity positive s k i rejected,
      Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]

end Stop

section V19

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {n size : ℕ} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (key : V19Grid.KeyWire F) (f : FunctionFamily d)

local notation "P" => V19PublicTheorem.protocol key f
local notation "V" => V19Abort.rule key f

variable (index : Fin size ≃ (before U D A (V19PublicTheorem.protocol key f) n).support) (m : ℕ)
  (capacity : V19NPResponseRegisters.Capacity index m) (positive : 0 < m)
local notation "L₀" => V19NPResponseRegisters.length index m capacity positive

/-- Apply the screened-out branch rule to the actual v19 public-stop
graph protocol and its canonical native response register. -/
theorem v19_kraus_fullColumns_zero (c : Choice L₀) (i : Fin size)
    (rejected : V19NPSelectedWire.screen U A P n V c.1.2.val (index i).val = none) :
    V19NPGraphPreparation.kraus L₀ c *
      V19NPResponsePreparation.fullColumns (NativeResponseSectors.sectors index m) i = 0 :=
  kraus_fullColumns_zero V index m capacity positive c i rejected

/-- The actual conditional selected-slot operation also gives zero on
a rejected prefix's posterior operator. -/
theorem v19_atEdge_apply_zero (s : Fin m) (i : Fin size)
    (rejected : V19NPSelectedWire.screen U A P n V s.val (index i).val = none)
    (ρ : Operator (response U A P n false (index i).val).dim) :
    (V19NPGraphPreparation.atEdge L₀ s).apply
      (V19NPResponsePreparation.fullColumns (NativeResponseSectors.sectors index m) i * ρ *
        (V19NPResponsePreparation.fullColumns (NativeResponseSectors.sectors index m) i)ᴴ) = 0 :=
  atEdge_apply_zero V index m capacity positive s i rejected ρ

end V19
end
end OwfCommit.V19NPScreenedFactors
