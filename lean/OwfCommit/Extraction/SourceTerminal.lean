import OwfCommit.Extraction.TreeSourceExtraction

/-! Terminal source branches built out of actual IH views and fully decoded
endpoint witnesses. Fingerprint and heavy classification are derived from
the decoded witness and the source verifier. -/
namespace OwfCommit.SourceTerminal

open NativeSourceInversion NativeIHSource InteractiveHashing TerminalWitness ThresholdParameters
open TreeSourceExtraction
open scoped Classical ENNReal
noncomputable section

private theorem some_pos {I : Type*} [Fintype I] (mass : I → ℝ)
    (h : 0 < ∑ i, mass i) : ∃ i, 0 < mass i := by
  by_contra! nonpositive
  exact (Finset.sum_nonpos fun i _ => nonpositive i).not_gt h

private theorem positive_event {I : Type*} [Fintype I] (accept : I → Prop) (s : State I)
    (h : 0 < eventMass accept s) : ∃ i, accept i ∧ 0 < ‖s i‖ ^ 2 := by
  unfold eventMass at h
  obtain ⟨i, pos⟩ := some_pos _ h
  by_cases selected : accept i
  · exact ⟨i, selected, by simpa only [ite_eq_left selected] using pos⟩
  · simp [selected] at pos

/-- A positive verified return comes from a matching, valid endpoint of
the very same terminal branch. The first endpoint retains its projected
record even after its full witness is read. -/
private theorem returned_endpoint (b : SourceTerminalBranch) (w : Fin b.witnesses)
    (h : 0 < returned b w) :
    (∃ i, (b.experiment.first i).witness = w ∧ (b.experiment.first i).valid = true ∧
      b.experiment.label (b.experiment.first i).index = b.target) ∨
    (∃ o, (b.experiment.last o).witness = w ∧ (b.experiment.last o).valid = true ∧
      b.experiment.label (b.experiment.last o).index = b.target) := by
  let E := b.experiment
  unfold returned at h
  obtain ⟨rec, pos⟩ := some_pos _ h
  let ψ := recordState E.first E.observation rec b.state
  change 0 < (if rec.valid = true then
    if E.label rec.index = b.target then eventMass (fun i => (E.first i).witness = w) ψ
    else eventMass (fun o => ((E.last o).valid = true ∧ E.label (E.last o).index = b.target) ∧
      (E.last o).witness = w) (E.resume rec ψ) else 0) at pos
  split at pos <;> rename_i valid
  · split at pos <;> rename_i matched
    · obtain ⟨i, hw, mass⟩ := positive_event _ _ pos
      have same : observe E.observation (E.first i) = rec := by
        by_contra different
        simp [ψ, recordState, different] at mass
      have hv : (E.first i).valid = rec.valid := congrArg Record.valid same
      have hi : (E.first i).index = rec.index := congrArg Record.index same
      exact Or.inl ⟨i, hw, hv.trans valid, (congrArg E.label hi).trans matched⟩
    · obtain ⟨o, ⟨⟨hv, hm⟩, hw⟩, _⟩ := positive_event _ _ pos
      exact Or.inr ⟨o, hw, hv, hm⟩
  · exact (lt_irrefl 0 pos).elim

variable {n d contexts seeds range : ℕ}
  (cut : Fin contexts → Fin n) (law : PMF (Fin contexts)) (f : Bits n → Bits d)
  (normal : output n 0 < n) (F : Fingerprints d range) (registers : Fin seeds ≃ Fin F.experiment.seeds)

local notation "G" => format cut law f normal F registers
local notation "Schedule" => schedule (d := d) cut law
local notation "IhIndex" => Fin (2^output n 0)
local notation "Obs" => Fin (seeds*range)

/-- The coarse observation is the fingerprint seed and the fingerprint of
the decoded OWF image, using the same hash as the source recorder. -/
private def observation (i : Fin contexts) (x : Bits n) (seed : Fin seeds) : Obs :=
  finProdFinEquiv (seed, (G).fingerprint i seed (f x))

private def labelCode (τ : PublicTranscript (pivots n d) (output n 0)) (z : IhIndex) :
    Fin (2^labelWidth n d) := PermutationDecoder.binary (labelWidth n d)
  (lookupIndex (PermutationDecoder.binary (output n 0)).symm τ z)

def wireValid (v : (Schedule).Context) (τ : PublicTranscript (pivots n d) (output n 0))
    (z : IhIndex) (x : Bits n) (seed : (G).Seed v.1) : Prop :=
  verifyWireLabel (pivots n d) (output n 0) (encodeFrom 0 τ)
    (List.ofFn ((PermutationDecoder.binary (output n 0)).symm z))
    (List.ofFn ((source (d := d) cut normal v.1).label (SourceHiding.paddedImage f x)
      (seed ∘ Fin.cast (seedWidth_eq cut normal v.1).symm))) = true

/-- The circuit fixes the initial and final openings, continuation and weighted input state.
Validity flags certify consistency with the source transcript. -/
structure Circuit (v : (Schedule).Context) where
  inputs : ℕ
  outputs : ℕ
  witnesses : ℕ
  transcript : PublicTranscript (pivots n d) (output n 0)
  decode : Fin witnesses → Bits n × Fin seeds × (G).Seed v.1
  first : Fin inputs → Opening IhIndex (Fin witnesses)
  last : Fin outputs → Opening IhIndex (Fin witnesses)
  resume : Record IhIndex Obs → State (Fin inputs) →ₗᵢ[ℂ] State (Fin outputs)
  state : State (Fin inputs)
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  firstValid : ∀ i, (first i).valid = true →
    wireValid cut law f normal F registers v transcript (first i).index
      (decode (first i).witness).1 (decode (first i).witness).2.2
  lastValid : ∀ j, (last j).valid = true →
    wireValid cut law f normal F registers v transcript (last j).index
      (decode (last j).witness).1 (decode (last j).witness).2.2

namespace Circuit

variable {cut law f normal F registers}
  {v : TargetSchedule.Context (schedule (d := d) cut law)} (B : Circuit cut law f normal F registers v)

def branch : SourceTerminalBranch where
  inputs := B.inputs
  outputs := B.outputs
  indices := 2^output n 0
  witnesses := B.witnesses
  observations := seeds*range
  labels := 2^labelWidth n d
  experiment := {
    label := labelCode B.transcript
    observation w := observation cut law f normal F registers v.1 (B.decode w).1 (B.decode w).2.1
    good value obs := (G).Good ((PermutationDecoder.binary (labelWidth n d)).symm value)
      (v.1, (finProdFinEquiv.symm obs).1, (finProdFinEquiv.symm obs).2)
    first := B.first
    last := B.last
    resume := B.resume }
  labelInjective := (PermutationDecoder.binary (labelWidth n d)).injective.comp
    (lookupIndex_injective (PermutationDecoder.binary (output n 0)).symm B.transcript)
  target := PermutationDecoder.binary (labelWidth n d) (target cut law f normal F registers v)
  state := B.state
  heavy w := (Schedule).heavy f v.1 (f (B.decode w).1)
  weight := B.weight
  weight_nonneg := B.weight_nonneg

theorem good (w : Fin B.witnesses) :
    B.branch.experiment.good B.branch.target (B.branch.experiment.observation w) ↔
      F.positive ((Schedule).heavy f v.1) (fun y => (Schedule).label v.1 v.2.1 y = v.2.2)
        (f (B.decode w).1) (registers (B.decode w).2.1) := by
  simp only [Circuit.branch, observation, Equiv.symm_apply_apply]
  unfold Format.Good Fingerprints.positive
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨F.value y, ?_, he⟩
    rw [Fingerprints.mem_bucket, Equiv.symm_apply_apply]
    exact (compatible cut law f normal F registers v y).mp hy
  · rintro ⟨y, hy, he⟩
    refine ⟨F.value.symm y, ?_, ?_⟩
    · exact (compatible cut law f normal F registers v _).mpr ((F.mem_bucket ..).mp hy)
    · change F.experiment.hash (registers (B.decode w).2.1) (F.value (F.value.symm y)) =
        F.experiment.hash (registers (B.decode w).2.1) (F.value (f (B.decode w).1))
      simpa only [Equiv.apply_symm_apply] using he

theorem verified (w : Fin B.witnesses) (h : 0 < B.branch.weight * returned B.branch w) :
    (Schedule).label v.1 v.2.1 (f (B.decode w).1) = v.2.2 := by
  have pos := pos_of_mul_pos_right h B.weight_nonneg
  have certify (z : IhIndex)
      (valid : wireValid cut law f normal F registers v B.transcript z (B.decode w).1 (B.decode w).2.2)
      (matched : labelCode B.transcript z = B.branch.target) :
      (Schedule).label v.1 v.2.1 (f (B.decode w).1) = v.2.2 :=
    returned_tag cut law f normal F registers v (PermutationDecoder.binary (output n 0)).symm
      B.transcript z (B.decode w).2.2 (B.decode w).1 ((PermutationDecoder.binary _).injective matched) valid
  rcases returned_endpoint B.branch w pos with ⟨i, hw, hv, hm⟩ | ⟨j, hw, hv, hm⟩
  · have valid := B.firstValid i hv
    change (B.first i).witness = w at hw
    rw [hw] at valid
    exact certify (B.first i).index valid hm
  · have valid := B.lastValid j hv
    change (B.last j).witness = w at hw
    rw [hw] at valid
    exact certify (B.last j).index valid hm

end Circuit

variable {cut law f normal F registers} {v : TargetSchedule.Context (schedule (d := d) cut law)} {count : ℕ}
  (B : Fin count → Circuit cut law f normal F registers v)

def decoded (h : ∑ j, (B j).weight * ‖(B j).state‖^2 ≤ 1) :
    DecodedFamily (Bits n × Fin F.experiment.seeds) where
  terminal := ⟨count,fun j => (B j).branch,h⟩
  decode j w := ((B j).decode w |>.1, registers ((B j).decode w).2.1)

/-- The decoded circuit supplies the readout. Only the fresh-seed row law
and the subnormalized history budget remain as numerical assumptions. -/
def readout (h : ∑ j, (B j).weight * ‖(B j).state‖^2 ≤ 1)
    (fresh : ∀ x g, (decoded B h).mass (x,g) =
    F.experiment.seedMass g * ∑ g', (decoded B h).mass (x,g')) :
    TargetReadout f F ((Schedule).heavy f v.1) (fun y => (Schedule).label v.1 v.2.1 y = v.2.2) where
  measured := decoded B h
  good j w _ := (B j).good w
  heavyClass _ _ _ := Iff.rfl
  verified j w pos := (B j).verified w pos
  fresh := fresh

open SourceStopExecution.Quantum NativeSourcePair

/-- When a compiled terminal row reads the witness after selecting the
endpoint, its uniform fingerprint factorization follows from that read. -/
def readoutOfPrepared {H : Type} [Fintype H] {witnessDim estimates : ℕ}
    [Nonempty (Fin F.experiment.seeds)]
    (h : ∑ j, (B j).weight * ‖(B j).state‖^2 ≤ 1)
    (uniform : ∀ g, F.experiment.seedMass g = ((PMF.uniformOfFintype (Fin F.experiment.seeds)) g).toReal)
    (weight : H → ℝ) (estimate : H → Fin estimates)
    (prepared : H → ProverInstruments.State witnessDim) (accept : H → Fin witnessDim → Prop)
    (decode : H → Fin witnessDim → Bits n)
    (rows : ∀ x g, (decoded B h).mass (x,g) = ∑ j, weight j *
      ∑ i, @ite ℝ (accept j i ∧ decode j i = x)
        (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))
        (((witnessRead (estimate j) (prepared j)) (some (estimate j,g,i))).toReal) 0) :
    TargetReadout f F ((Schedule).heavy f v.1) (fun y => (Schedule).label v.1 v.2.1 y = v.2.2) :=
  readout B h fun x g => by
    have factor : (decoded B h).mass (x,g) =
        ((PMF.uniformOfFintype (Fin F.experiment.seeds)) g).toReal * ∑ g', (decoded B h).mass (x,g') :=
      fresh_from_prepared_rows (X := Bits n) (seeds := F.experiment.seeds)
        (decoded B h) weight estimate prepared accept decode rows x g
    exact factor.trans (congrArg (fun p => p * ∑ g', (decoded B h).mass (x,g')) (uniform g).symm)

end
end OwfCommit.SourceTerminal
