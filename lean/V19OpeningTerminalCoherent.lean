import V19OpeningTerminalDecode

/-! The coherent terminal arm uses the original full-answer word, the
addressed earlier-bit filter, and the full-to-cycle readout word. -/
namespace OwfCommit.V19OpeningTerminalCoherent

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix ProverInstruments
open EdgeDephasing ProverResponseLaw ResponseMeasurement SimulatorCost V19NPLocalResponse V19SharedOpeningProgram
open V19OpeningCommonLayoutCore
open V19OpeningCommonLayoutSemantic (coreDim coreColumns coreOutput reflection reachedEmbedding)
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2000

open private OwfCommit.NativeResponseSectors.insert_gram from NativeResponseSectors
open private OwfCommit.V19NPLocalOpening.selection_push OwfCommit.V19NPLocalOpening.dephase_push from V19NPLocalOpening
open private OwfCommit.V19NPLocalResponse.oneRow OwfCommit.V19NPLocalResponse.oneRow_bit
  OwfCommit.V19NPLocalResponse.verifyLabel OwfCommit.V19NPLocalResponse.oneRow_verify from V19NPLocalResponse

noncomputable section

local notation "push" => V19CHVBranchTransport.embed
local notation "E[" e "]" => ProverResponseLaw.insert e

theorem filter_columns {q w d : ℕ} (J : Fin w ↪ Fin q)
    (keep : Fin q → Bool) (localKeep : Fin w → Bool) (matchKeep : ∀ i, keep (J i) = localKeep i)
    (F : Matrix (Fin q) (Fin d) ℂ) (B : Matrix (Fin w) (Fin d) ℂ) (initializedColumns : F = E[J] * B) :
    selectionProjector keep * F = E[J] * (selectionProjector localKeep * B) := by
  rw [initializedColumns,← Matrix.mul_assoc,select_intertwines J keep localKeep matchKeep,Matrix.mul_assoc]

theorem screened_push {q w : ℕ} (J : Fin w ↪ Fin q) (verify bit : Fin q → Bool)
    (v b : Fin w → Bool) (verification : ∀ i, verify (J i) = v i)
    (label : ∀ i, bit (J i) = b i) (measure : Bool) (ρ : Operator w) :
    V19NPLocalOpening.screened verify bit measure (push E[J] ρ) =
      push E[J] (V19NPLocalOpening.screened v b measure ρ) := by
  cases measure
  · exact OwfCommit.V19NPLocalOpening.selection_push J _ _ verification ρ
  · simp only [V19NPLocalOpening.screened,ite_true,
      OwfCommit.V19NPLocalOpening.selection_push J _ _ verification,
      OwfCommit.V19NPLocalOpening.dephase_push J _ _ label]

/-- Compare physical scores through initialized rotation columns. The
verification and the optional bit measurement occur before rotation. -/
theorem rotated_score {q w : ℕ} (J L : Fin w ↪ Fin q) (M : Operator q) (W : Operator w)
    (rotation : M * E[J] = E[L] * W) (verify bit accept : Fin q → Bool)
    (v b a : Fin w → Bool) (verification : ∀ i, verify (J i) = v i)
    (label : ∀ i, bit (J i) = b i) (readout : ∀ i, accept (L i) = a i)
    (measure : Bool) (ρ : Operator w) :
    V19NPLocalOpening.armScore (Mᴴ * selectionProjector accept * M) verify bit measure (push E[J] ρ) =
      V19NPLocalOpening.armScore (Wᴴ * selectionProjector a * W) v b measure ρ := by
  let σ := V19NPLocalOpening.screened v b measure ρ
  rw [V19NPLocalOpening.armScore,V19NPLocalOpening.armScore,screened_push J _ _ _ _ verification label]
  change ((Mᴴ * selectionProjector accept * M) * (E[J] * σ * E[J]ᴴ)).trace.re =
    ((Wᴴ * selectionProjector a * W) * σ).trace.re
  have measureTrace (F G : Operator q) (K : Matrix (Fin q) (Fin w) ℂ) :
      ((Fᴴ * G * F) * (K * σ * Kᴴ)).trace =
        ((G * ((F * K) * σ * (F * K)ᴴ))).trace := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Fᴴ]
    simp only [Matrix.mul_assoc]
  have act := select_intertwines L accept a readout
  rw [measureTrace M _ E[J],rotation]
  change (selectionProjector accept * (E[L] * W * σ * (E[L] * W)ᴴ)).trace.re = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (E[L] * (selectionProjector a * W * σ * Wᴴ) * E[L]ᴴ).trace.re := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (selectionProjector accept) E[L],act,Matrix.mul_assoc E[L]]
    _ = (selectionProjector a * W * σ * Wᴴ).trace.re := by
      rw [Matrix.trace_mul_cycle,OwfCommit.NativeResponseSectors.insert_gram,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.trace_mul_comm _ Wᴴ]
      simp only [Matrix.mul_assoc]

section History

set_option allowUnsafeReducibility true in
attribute [local reducible] V19NPGenerator.install V19SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

variable {R : Relation} (A : Program R) (P : BitProtocol) (n p : ℕ)
  (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) (c : Message) (ρ : State (2^p))

local notation "U" => V19NPGenerator.install (uniformFamily R) uniformGenerators
local notation "history" => (Prepared.live x G j t ⟨2^p,c,ρ⟩ : Prepared ((U).machines.Memory A n) P n)
local notation "W" => adaptiveAnswers A n p x G j t c
local notation "fit" => adaptiveFit A n p x G j t c
local notation "phys" => placement W fit
local notation "sem" => reachedEmbedding A P n x G j t c ρ
local notation "Q" => 2^(V19OpeningCommonLayout.width p (adaptiveEnv A n p x G j t c))
local notation "L[" m "," b "]" => V19OpeningTerminalDecode.layout A n p x G j t c m b
local notation "R[" m "," b "]" => responseLayout history m b

def keep {d m : ℕ} (L : Layout d m) (s : Fin m) (past : Fin s.val → Bool) (i : Fin d) : Bool :=
  (L.flag P n false i && L.full.labels.present s i) &&
    decide ((fun k : Fin s.val => L.full.labels.measuredBit ⟨k.val,k.isLt.trans s.isLt⟩ i) = past)

private theorem keep_oneRow {d m : ℕ} (L : Layout d m) (s : Fin m) (past : Fin s.val → Bool)
    (i : Fin d) : keep P n (OwfCommit.V19NPLocalResponse.oneRow L i) s past 0 = keep P n L s past i := by
  simp only [keep,OwfCommit.V19NPLocalResponse.oneRow_bit]
  rfl

theorem keep_common {m : ℕ} (s : Fin m) (past : Fin s.val → Bool) (i : Fin (coreDim W)) :
    keep P n L[m,false] s past (phys i) = keep P n R[m,false] s past (sem i) := by
  simpa only [keep_oneRow] using congrArg (fun L : Layout 1 m => keep P n L s past 0)
    (V19OpeningTerminalDecode.layout_common A P n p x G j t c ρ false i)

theorem flag_common {m : ℕ} (b : Bool) (i : Fin (coreDim W)) :
    L[m,b].flag P n b (phys i) = R[m,b].flag P n b (sem i) :=
  congrArg (fun L : Layout 1 m => L.flag P n b 0)
    (V19OpeningTerminalDecode.layout_common A P n p x G j t c ρ b i)

theorem bit_common {m : ℕ} (s : Fin m) (i : Fin (coreDim W)) :
    L[m,false].full.labels.measuredBit s (phys i) = R[m,false].full.labels.measuredBit s (sem i) := by
  simpa only [OwfCommit.V19NPLocalResponse.oneRow_bit] using
    congrArg (fun L : Layout 1 m => L.full.labels.measuredBit s 0)
      (V19OpeningTerminalDecode.layout_common A P n p x G j t c ρ false i)

theorem verify_common {m : ℕ} (s : Fin m) (i : Fin (coreDim W)) :
    OwfCommit.V19NPLocalResponse.verifyLabel L[m,false].full.labels P n s (phys i) =
      OwfCommit.V19NPLocalResponse.verifyLabel R[m,false].full.labels P n s (sem i) := by
  simpa only [OwfCommit.V19NPLocalResponse.oneRow_verify] using
    congrArg (fun L : Layout 1 m => OwfCommit.V19NPLocalResponse.verifyLabel L.full.labels P n s 0)
      (V19OpeningTerminalDecode.layout_common A P n p x G j t c ρ false i)

def rotate : Operator (coreDim W) := reflection W true * reflection W false

theorem physical_rotation :
    run (rotationWord A n p x G j t c) * E[phys] = E[phys] * rotate A n p x G j t c := by
  have star₀ : (run (V19OpeningCommonLayout.word W fit false))ᴴ =
      run (V19OpeningCommonLayout.word W fit false) := by
    rw [V19OpeningCommonLayout.reflection_exact,V19ResponseReflection.hermitian]
  rw [rotationWord,run_append,run_backward,star₀,Matrix.mul_assoc,
    intertwines W fit (adaptiveCanonical A n p x G j t c) false,← Matrix.mul_assoc,
    intertwines W fit (adaptiveCanonical A n p x G j t c) true, Matrix.mul_assoc]
  rfl

theorem semantic_rotation : (rotation history).val * E[sem] = E[sem] * rotate A n p x G j t c := by
  have star₀ : (responseGate history false).valᴴ = (responseGate history false).val :=
    V19ResponseReflection.hermitian _ _
  change ((responseGate history true).val * (responseGate history false).valᴴ) * E[sem] = _
  rw [star₀,Matrix.mul_assoc,
    V19OpeningCommonLayoutSemantic.reached_intertwines A P n x G j t c ρ false,← Matrix.mul_assoc,
    V19OpeningCommonLayoutSemantic.reached_intertwines A P n x G j t c ρ true,Matrix.mul_assoc]
  rfl

/-- Opening preparation for the retained earlier-bit pattern executes the
literal addressed full response before applying the graph filter. -/
def columns {m : ℕ} (s : Fin m) (past : Fin s.val → Bool) : Matrix (Fin Q) (Fin (2^p)) ℂ :=
  selectionProjector (keep P n L[m,false] s past) *
    (run (V19OpeningCommonLayout.word W fit false) *
      E[V19OpeningCommonLayout.inputCoord p (adaptiveEnv A n p x G j t c)])

/-- Run the literal rotation and measure the cycle verifier's predicate on
the resulting physical response address. -/
def effect (m : ℕ) : Operator Q :=
  let V := run (rotationWord A n p x G j t c)
  Vᴴ * selectionProjector (L[m,true].flag P n true) * V

def score {m : ℕ} (s : Fin m) (past : Fin s.val → Bool) (measure : Bool) (σ : Operator (2^p)) : ℝ :=
  V19NPLocalOpening.armScore (effect A P n p x G j t c m)
    (OwfCommit.V19NPLocalResponse.verifyLabel L[m,false].full.labels P n s)
    (L[m,false].full.labels.measuredBit s) measure (push (columns A P n p x G j t c s past) σ)

open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse

attribute [local irreducible] V19OpeningCommonLayout.word V19SharedOpeningProgram.adaptivePhysical

theorem full_columns :
    run (V19OpeningCommonLayout.word W fit false) *
      E[V19OpeningCommonLayout.inputCoord p (adaptiveEnv A n p x G j t c)] =
    E[phys] * coreColumns W false := by
  let L := V19OpeningCommonLayout.liveCoord (p := p) (fit false) false
  let B := E[coreOutput W false]
  let M := (W false).columns
  have coordinate : E[phys] * B = E[L] :=
    (OwfCommit.V19NPLocalResponse.insert_comp phys (coreOutput W false)).trans
      (congrArg ProverResponseLaw.insert (placement_output W fit false))
  calc
    _ = E[L] * M := V19OpeningCommonLayout.initialized W fit (adaptiveCanonical A n p x G j t c) false
    _ = (E[phys] * B) * M := congrArg (· * M) coordinate.symm
    _ = _ := Matrix.mul_assoc E[phys] B M

/-- Equality of the coherent arm on the very same mixed state for each
earlier-bit report, with either choice of external bit measurement. -/
theorem score_eq {m : ℕ} (s : Fin m) (past : Fin s.val → Bool) (measure : Bool) (σ : Operator (2^p)) :
    score A P n p x G j t c s past measure σ =
      V19NPLocalOpening.coherentScore history s past measure σ := by
  let exactKeep i := keep P n R[m,false] s past (sem i)
  let X := selectionProjector exactKeep * coreColumns W false
  have semCol : coherentFilter history s past * responseColumns history false = E[sem] * X :=
    filter_columns sem (keep P n R[m,false] s past) exactKeep (fun _ => rfl)
      (responseColumns history false) (coreColumns W false)
      (V19OpeningCommonLayoutSemantic.reachedColumns A P n x G j t c ρ false).symm
  have physCol : columns A P n p x G j t c s past = E[phys] * X :=
    filter_columns phys (keep P n L[m,false] s past) exactKeep
      (keep_common A P n p x G j t c ρ s past) _ (coreColumns W false) (full_columns A n p x G j t c)
  let coreVerify i := OwfCommit.V19NPLocalResponse.verifyLabel R[m,false].full.labels P n s (sem i)
  let coreBit i := R[m,false].full.labels.measuredBit s (sem i)
  let coreAccept i := R[m,true].flag P n true (sem i)
  let Sp := V19NPLocalOpening.armScore (effect A P n p x G j t c m)
    (OwfCommit.V19NPLocalResponse.verifyLabel L[m,false].full.labels P n s)
    (L[m,false].full.labels.measuredBit s) measure
  let Ss := V19NPLocalOpening.armScore (cycleEffect history m)
    (OwfCommit.V19NPLocalResponse.verifyLabel R[m,false].full.labels P n s)
    (R[m,false].full.labels.measuredBit s) measure
  let M := run (rotationWord A n p x G j t c)
  let S := (rotation history).val
  let C := rotate A n p x G j t c
  have hPhys := (congrArg (fun M : Matrix (Fin Q) (Fin (2^p)) ℂ => push M σ) physCol).trans
    (V19CHVBranchTransport.embed_embed E[phys] X σ).symm
  have hSem := (congrArg (fun M : Matrix (Fin (workDim history)) (Fin (2^p)) ℂ => push M σ) semCol).trans
    (V19CHVBranchTransport.embed_embed E[sem] X σ).symm
  have physical := rotated_score phys phys M C (physical_rotation A n p x G j t c)
    (OwfCommit.V19NPLocalResponse.verifyLabel L[m,false].full.labels P n s)
    (L[m,false].full.labels.measuredBit s) (L[m,true].flag P n true)
    coreVerify coreBit coreAccept (verify_common A P n p x G j t c ρ s)
    (bit_common A P n p x G j t c ρ s) (flag_common A P n p x G j t c ρ true) measure (push X σ)
  have semantic := rotated_score sem sem S C (semantic_rotation A P n p x G j t c ρ)
    (OwfCommit.V19NPLocalResponse.verifyLabel R[m,false].full.labels P n s)
    (R[m,false].full.labels.measuredBit s) (R[m,true].flag P n true)
    coreVerify coreBit coreAccept (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) measure (push X σ)
  exact (congrArg Sp hPhys).trans (physical.trans (semantic.symm.trans (congrArg Ss hSem.symm)))

end History
end
end OwfCommit.V19OpeningTerminalCoherent
