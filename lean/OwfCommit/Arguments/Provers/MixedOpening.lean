import OwfCommit.Arguments.Provers.MixedCommit
import OwfCommit.Arguments.Provers.OpeningAttack

/-! Install a common opening test on the selected branch of one mixed
native commit, and retain the original branch weights. -/
namespace OwfCommit.NPMixedOpening

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments
open CHVBlockwise NPMixedCommit NPOpeningAttack
open scoped Classical ComplexOrder MatrixOrder ENNReal
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open private OwfCommit.CHVQueryExecution.includeBasis OwfCommit.CHVQueryExecution.include_isometry
  from OwfCommit.Extraction.CHV.QueryExecution
open private OwfCommit.CHVLeafScore.basis_compress from OwfCommit.Extraction.CHV.LeafScore
open private OwfCommit.NPOpeningAttack.Preparation.channel_entry OwfCommit.NPOpeningAttack.Preparation.liveIndex
  from OwfCommit.Arguments.Provers.OpeningAttack
open private OwfCommit.NativeSenderOpening.run_finite from OwfCommit.Binding.NativeSenderOpening

section Blocks

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {e : ℕ}

private def memoryInclusion (i : ι) : Matrix (Fin (dimension d)) (Fin (d i)) ℂ :=
  OwfCommit.CHVQueryExecution.includeBasis
    (ProverResponseLaw.component (layout d).symm.toEmbedding i)

private theorem column_isometry (i : ι) :
    (memoryInclusion (d := d) i)ᴴ * memoryInclusion (d := d) i = (1 : Operator (d i)) :=
  OwfCommit.CHVQueryExecution.include_isometry _

private theorem sector_compression (i : ι) (ρ : Operator (dimension d)) :
    (memoryInclusion i)ᴴ * ρ * memoryInclusion i = sector (layout d) ρ i :=
  OwfCommit.CHVLeafScore.basis_compress (fun x => (layout d).symm ⟨i,x⟩) (memoryInclusion i) ρ
    (fun _ _ => rfl)

private theorem complement (i : ι) :
    ((1 : Operator (dimension d)) - memoryInclusion (d := d) i * (memoryInclusion (d := d) i)ᴴ).PosSemidef := by
  let E := memoryInclusion (d := d) i
  let Q := E * Eᴴ
  have self : Qᴴ = Q := by simp [Q,Matrix.conjTranspose_mul]
  have square : Q * Q = Q := by
    change (E * Eᴴ) * (E * Eᴴ) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ,column_isometry,Matrix.one_mul]
  have gram : (1-Q)ᴴ * (1-Q) = 1-Q := by
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,self,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one,square,sub_self,sub_zero]
  exact gram ▸ Matrix.posSemidef_conjTranspose_mul_self (1-Q)

/-- Use the selected memory sector as input to the actual opening
Kraus operators. Every other sector belongs to the residual reject. -/
def lift (i : ι) (K : Preparation (d i) e) : Preparation (dimension d) e where
  rank := K.rank
  kraus a := K.kraus a * (memoryInclusion i)ᴴ
  residual := by
    let E := memoryInclusion (d := d) i
    let G := ∑ a, (K.kraus a)ᴴ * K.kraus a
    change (1 - ∑ a, (K.kraus a * Eᴴ)ᴴ * (K.kraus a * Eᴴ)).PosSemidef
    have gram (a : Fin K.rank) : (K.kraus a * Eᴴ)ᴴ * (K.kraus a * Eᴴ) =
        E * ((K.kraus a)ᴴ * K.kraus a) * Eᴴ := by
      simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [gram]
    rw [← Matrix.sum_mul,← Matrix.mul_sum]
    change (1 - E * G * Eᴴ).PosSemidef
    have eq : 1 - E * G * Eᴴ = (1 - E * Eᴴ) + E * (1-G) * Eᴴ := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
      abel
    rw [eq]
    exact (complement i).add (K.residual.mul_mul_conjTranspose_same E)

theorem lift_apply (i : ι) (K : Preparation (d i) e) (ρ : Operator (dimension d)) :
    (lift i K).apply ρ = K.apply (sector (layout d) ρ i) := by
  rw [← sector_compression i ρ]
  unfold Preparation.apply lift
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

@[simp] theorem lift_apply_insert (i : ι) (K : Preparation (d i) e) (σ : State (d i)) :
    (lift i K).apply (insert i σ).density = K.apply σ.density := by
  rw [lift_apply,insert_sector]

private def reject (d e : ℕ) : Preparation d e where
  rank := 0
  kraus k := k.elim0
  residual := by simpa using (Matrix.PosSemidef.one (n := Fin d) (R := ℂ))

end Blocks

section Weighted

variable {X : Type} {k : ℕ} (μ : PMF X) (idx : Fin k ≃ μ.support)

private def labelLaw : PMF (Fin k) :=
  PMF.ofFintype (fun a => μ (idx a).val) (by
    have hs : Function.support (μ : X → ℝ≥0∞) ⊆ μ.support := fun x hx => (PMF.mem_support_iff _ _).mpr hx
    rw [← tsum_fintype (L := SummationFilter.unconditional (Fin k)), idx.tsum_eq (fun x => μ x.val),
      tsum_subtype_eq_of_support_subset hs, μ.tsum_coe])

private theorem labelLaw_map : (labelLaw μ idx).map (fun a => (idx a).val) = μ := by
  ext x
  rw [PMF.map_apply,tsum_fintype]
  change (∑ a, if x = (idx a).val then μ (idx a).val else 0) = μ x
  by_cases live : x ∈ μ.support
  · let t := idx.symm ⟨x,live⟩
    have hit : (idx t).val = x := congrArg Subtype.val (idx.apply_symm_apply ⟨x,live⟩)
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · simp [hit]
    · intro a _ diff
      have miss : x ≠ (idx a).val := fun h => diff (idx.injective (Subtype.ext (h.symm.trans hit.symm)))
      simp [miss]
  · have zero : μ x = 0 := by
      by_contra nonzero
      exact live ((PMF.mem_support_iff _ _).mpr nonzero)
    rw [zero]
    apply Finset.sum_eq_zero
    intro a _
    have neq : x ≠ (idx a).val := fun h => live (h.symm ▸ (idx a).property)
    simp [neq]

private theorem full_sum [Fintype X] {e : ℕ} (f : X → Operator e) :
    (∑ a, ProverResponseLaw.prefixWeight μ idx a • f (idx a).val) = ∑ x, (μ x).toReal • f x := by
  let g (x : X) := (μ x).toReal • f x
  have support : Function.support g ⊆ μ.support := by
    intro x hx
    apply (PMF.mem_support_iff _ _).mpr
    intro zero
    exact hx (by simp [g,zero])
  change (∑ a, g (idx a).val) = ∑ x, g x
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin k)),idx.tsum_eq (fun x => g x.val),
    tsum_subtype_eq_of_support_subset support,tsum_fintype]

end Weighted

section Selected

variable {ι : Type} [Fintype ι] (branches : ι → Circuit) (prior : PMF ι) (S : OpeningTest)

local notation "M" => (commitCircuit branches prior)
local notation "memoryAt" => (fun i => (branches i).memory)

variable (finish : ∀ i, Transcript → (branches i).Control → Preparation (branches i).memory S.dim)

def mixedFinish (t : Transcript) : (M).Control → Preparation (M).memory S.dim
  | none => reject _ _
  | some ⟨i,c⟩ => lift (d := memoryAt) i (finish i t c)

def guardedFinish := restrictToTranscript M S (mixedFinish branches prior S finish)

def installed : Circuit := install M S (guardedFinish branches prior S finish)

theorem installed_live_entry (t : Transcript) (i : ι) (c : (branches i).Control)
    (σ : State (branches i).memory) (a b : Fin S.dim) :
    (((installed branches prior S finish).prepare t (some ⟨i,c⟩)).apply (insert (d := memoryAt) i σ).density)
      (OwfCommit.NPOpeningAttack.Preparation.liveIndex S.dim (M).memory a)
      (OwfCommit.NPOpeningAttack.Preparation.liveIndex S.dim (M).memory b) =
      ((restrictToTranscript (branches i) S (finish i) t c).apply σ.density) a b := by
  change ((guardedFinish branches prior S finish t (some ⟨i,c⟩)).channel.apply (insert (d := memoryAt) i σ).density)
    _ _ = _
  rw [OwfCommit.NPOpeningAttack.Preparation.channel_entry]
  simp only [guardedFinish,restrictToTranscript,mixedFinish,Preparation.restrict_entry,lift_apply_insert]

variable (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

local notation "law" => (fun i => NativeSenderOpening.run (branches i) P n live)
local notation "enum" => (fun i => NativeSenderOpening.index (branches i) P n live)
local notation "labelCount" => (fun i => @Fintype.card (law i).support
  (OwfCommit.NativeSenderOpening.run_finite (branches i) P n live (P.rounds n)).fintype)
local notation "Labels" => (Σ i, Fin (labelCount i))

private def labeledLaw : PMF Labels :=
  prior.bind fun i => (labelLaw (law i) (enum i)).map (Sigma.mk i)

private def readLabel (a : Labels) : Option (Position M P n) :=
  ((enum a.1) a.2).val.map (position branches prior P n a.1)

private theorem labeledLaw_map (positive : 0 < P.rounds n) :
    NativeSenderOpening.run M P n live =
      (labeledLaw branches prior P n live).map (readLabel branches prior P n live) := by
  rw [run_eq branches prior P n live positive,labeledLaw,PMF.map_bind]
  apply congrArg (PMF.bind prior)
  funext i
  rw [PMF.map_comp]
  change _ = (labelLaw (law i) (enum i)).map
    (Option.map (position branches prior P n i) ∘ (fun a => ((enum i) a).val))
  rw [← PMF.map_comp,labelLaw_map]

omit [Fintype ι] in
private theorem labeledLaw_at (i : ι) (a : Fin (labelCount i)) :
    labeledLaw branches prior P n live ⟨i,a⟩ = prior i * (law i) ((enum i) a).val := by
  rw [labeledLaw,PMF.bind_apply,tsum_eq_single i]
  · rw [PMF.map_apply,tsum_eq_single a]
    · simp [labelLaw]
    · intro b diff
      have miss : (⟨i,a⟩ : Labels) ≠ ⟨i,b⟩ := fun h => diff (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
      simp [miss]
  · intro j diff
    rw [PMF.map_apply]
    have miss (b : Fin (labelCount j)) : (⟨i,a⟩ : Labels) ≠ ⟨j,b⟩ :=
      fun h => diff (congrArg Sigma.fst h).symm
    simp [miss]

private theorem prepared_map_full {C : Circuit} {X : Type} [Fintype X] (μ : PMF X)
    (read : X → Option (Position C P n)) (ready : NativeSenderOpening.run C P n live = μ.map read)
    (K : Transcript → C.Control → Preparation C.memory S.dim) :
    preparedDensity C S K P n live = ∑ a, (μ a).toReal • branchDensity C S K P n (read a) := by
  let _ : Fintype μ.support := Fintype.ofFinite _
  let idx := (Fintype.equivFin μ.support).symm
  rw [preparedDensity_map C S K P n live μ idx read ready]
  exact full_sum μ idx (fun a => branchDensity C S K P n (read a))

private theorem prepared_mix (positive : 0 < P.rounds n)
    (K : Transcript → (M).Control → Preparation (M).memory S.dim)
    (localFinish : ∀ i, Transcript → (branches i).Control → Preparation (branches i).memory S.dim)
    (agrees : ∀ (i : ι) (p : Position (branches i) P n),
      (K p.transcript (some ⟨i,p.control⟩)).apply (insert (d := memoryAt) i p.state).density =
        (localFinish i p.transcript p.control).apply p.state.density) :
    preparedDensity M S K P n live =
      ∑ i, (prior i).toReal • preparedDensity (branches i) S (localFinish i) P n live := by
  rw [prepared_map_full S P n live _ _ (labeledLaw_map branches prior P n live positive),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp only [preparedDensity,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [labeledLaw_at,ENNReal.toReal_mul,mul_smul]
  simp only [ProverResponseLaw.prefixWeight]
  change (prior i).toReal • ((law i) ((enum i) a).val).toReal •
      branchDensity M S K P n (((enum i) a).val.map (position branches prior P n i)) = _
  cases ((enum i) a).val with
  | none => rfl
  | some p =>
    change (prior i).toReal • ((law i) (some p)).toReal •
      (K p.transcript (some ⟨i,p.control⟩)).apply (insert (d := memoryAt) i p.state).density = _
    rw [agrees]
    rfl

theorem preparedDensity_eq (positive : 0 < P.rounds n) :
    preparedDensity M S (mixedFinish branches prior S finish) P n live =
      ∑ i, (prior i).toReal • preparedDensity (branches i) S (finish i) P n live := by
  apply prepared_mix branches prior S P n live positive
  intro i p
  exact lift_apply_insert (d := memoryAt) i (finish i p.transcript p.control) p.state

/-- Each prechallenge contribution is guarded by the actual reached
transcript, and the weights are those of the original private choice. -/
theorem guardedPreparedDensity_eq (positive : 0 < P.rounds n) :
    preparedDensity M S (guardedFinish branches prior S finish) P n live =
      ∑ i, (prior i).toReal • preparedDensity (branches i) S
        (restrictToTranscript (branches i) S (finish i)) P n live := by
  apply prepared_mix branches prior S P n live positive
  intro i p
  ext a b : 1
  simp only [guardedFinish,restrictToTranscript,mixedFinish,Preparation.restrict_entry,lift_apply_insert]

theorem calibration (positive : 0 < P.rounds n)
    (density : ∀ a b, P.verify n (S.transcript a) (S.bit a) (S.witness a) = true →
      P.verify n (S.transcript b) (S.bit b) (S.witness b) = true →
      S.state a b = (∑ i, (prior i).toReal • preparedDensity (branches i) S
        (restrictToTranscript (branches i) S (finish i)) P n live) a b) :
    Calibration M S (guardedFinish branches prior S finish) P n live := by
  apply Calibration.ofRestrictedDensity
  intro a b ha hb
  rw [show restrictToTranscript M S (mixedFinish branches prior S finish) = guardedFinish branches prior S finish from rfl,
    guardedPreparedDensity_eq branches prior S finish P n live positive]
  exact density a b ha hb

end Selected
end
end OwfCommit.NPMixedOpening
