import OwfCommit.Extraction.NativeResponseSectors
import OwfCommit.Recording.Coverage.MarkedMass
import Mathlib.Analysis.Matrix.Order

/-! Install an opening circuit after the actual native commit interaction.
Its selected operation may be trace-decreasing. A separate reject register
completes it to a channel, without contributing to either opening score. -/
namespace OwfCommit.NPOpeningAttack

open Matrix ClassicalInteraction ProverInstruments NativeSenderOpening OutputChannel
open scoped Classical ComplexOrder MatrixOrder ENNReal

noncomputable section

/-- The operation that prepares the genuine opening register. The
missing trace belongs to a terminal rejection. -/
structure Preparation (d e : ℕ) where
  rank : ℕ
  kraus : Fin rank → Matrix (Fin e) (Fin d) ℂ
  residual : (1 - ∑ i, (kraus i)ᴴ * kraus i).PosSemidef

namespace Preparation

variable {d e : ℕ} (K : Preparation d e)

def apply (ρ : Operator d) : Operator e := ∑ i, K.kraus i * ρ * (K.kraus i)ᴴ

private def residualKraus : Operator d := CFC.sqrt (1 - ∑ i, (K.kraus i)ᴴ * K.kraus i)

private theorem sqrt_gram {v : ℕ} (M : Operator v) (pos : M.PosSemidef) :
    (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
  rw [(CFC.sqrt_nonneg M).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ pos.nonneg]

private def outputIndex (e d : ℕ) : Fin (e+d) ≃ Fin e ⊕ Fin d := finSumFinEquiv.symm

private def liveRows (A : Matrix (Fin e) (Fin d) ℂ) : Matrix (Fin (e+d)) (Fin d) ℂ :=
  fun i j => Sum.elim (fun k => A k j) (fun _ => 0) (outputIndex e d i)

private def failRows (A : Operator d) : Matrix (Fin (e+d)) (Fin d) ℂ :=
  fun i j => Sum.elim (fun _ => 0) (fun k => A k j) (outputIndex e d i)

private theorem live_gram (A : Matrix (Fin e) (Fin d) ℂ) : (liveRows A)ᴴ * liveRows A = Aᴴ * A := by
  ext i j : 1
  rw [Matrix.mul_apply, ← (outputIndex e d).symm.sum_comp]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, liveRows, Fintype.sum_sum_type]

private theorem fail_gram (A : Operator d) : (failRows (e := e) A)ᴴ * failRows (e := e) A = Aᴴ * A := by
  ext i j : 1
  rw [Matrix.mul_apply, ← (outputIndex e d).symm.sum_comp]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, failRows, Fintype.sum_sum_type]

private def krausIndex : Fin (K.rank+1) ≃ Option (Fin K.rank) := finSuccEquiv' (Fin.last K.rank)

private def paddedKraus : Option (Fin K.rank) → Matrix (Fin (e+d)) (Fin d) ℂ
  | some i => liveRows (K.kraus i)
  | none => failRows K.residualKraus

/-- Complete the physical opening preparation on the original input.
Success and rejection use orthogonal output basis registers. -/
def channel : Channel d (e+d) where
  rank := K.rank+1
  kraus i := K.paddedKraus (K.krausIndex i)
  complete := by
    rw [K.krausIndex.sum_comp (fun i => (K.paddedKraus i)ᴴ * K.paddedKraus i), Fintype.sum_option]
    simp only [paddedKraus, live_gram, fail_gram, residualKraus, sqrt_gram _ K.residual]
    abel

private def liveIndex (e d : ℕ) : Fin e → Fin (e+d) := fun i => (outputIndex e d).symm (.inl i)

private theorem channel_entry (ρ : Operator d) (i j : Fin e) :
    K.channel.apply ρ (liveIndex e d i) (liveIndex e d j) = K.apply ρ i j := by
  change (∑ i, K.paddedKraus (K.krausIndex i) * ρ * (K.paddedKraus (K.krausIndex i))ᴴ)
    (liveIndex e d i) (liveIndex e d j) = (∑ i, K.kraus i * ρ * (K.kraus i)ᴴ) i j
  rw [K.krausIndex.sum_comp (fun i => K.paddedKraus i * ρ * (K.paddedKraus i)ᴴ), Fintype.sum_option]
  simp [paddedKraus, liveRows, failRows, liveIndex, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

private def effectInstrument {v : ℕ} (E : Operator v) (pos : E.PosSemidef) (comp : (1-E).PosSemidef) :
    Instrument Bool v where
  rank _ := 1
  kraus b _ := if b then CFC.sqrt E else CFC.sqrt (1-E)
  complete := by
    simp only [Fintype.sum_bool, Fintype.sum_unique, Bool.false_eq_true, ite_true, ite_false,
      sqrt_gram _ pos, sqrt_gram _ comp]
    abel

private theorem effectInstrument_read {v : ℕ} (E : Operator v) (pos : E.PosSemidef) (comp : (1-E).PosSemidef) :
    NativeSenderOpening.readEffect (effectInstrument E pos comp) true = E := by
  change (∑ _ : Fin 1, (CFC.sqrt E)ᴴ * CFC.sqrt E) = E
  rw [Fintype.sum_unique, sqrt_gram _ pos]

private def padEffect (E : Operator e) : Operator (e+d) :=
  (Matrix.fromBlocks E 0 0 (0 : Operator d)).submatrix (outputIndex e d) (outputIndex e d)

private theorem padded_pos (E : Operator e) (pos : E.PosSemidef) : (padEffect (d := d) E).PosSemidef := by
  let R := Matrix.fromBlocks (CFC.sqrt E) 0 0 (0 : Operator d)
  have gram : Rᴴ * R = Matrix.fromBlocks E 0 0 (0 : Operator d) := by
    simp only [R, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, sqrt_gram _ pos]
  rw [padEffect, ← gram]
  exact (Matrix.posSemidef_conjTranspose_mul_self R).submatrix _

private theorem padded_comp (E : Operator e) (comp : (1-E).PosSemidef) : (1-padEffect (d := d) E).PosSemidef := by
  let R := Matrix.fromBlocks (CFC.sqrt (1-E)) 0 0 (1 : Operator d)
  have gram : Rᴴ * R = Matrix.fromBlocks (1-E) 0 0 (1 : Operator d) := by
    simp only [R, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.one_mul, sqrt_gram _ comp]
  have eq : 1-padEffect (d := d) E = (Rᴴ * R).submatrix (outputIndex e d) (outputIndex e d) := by
    rw [gram]
    ext i j : 1
    obtain ⟨i,rfl⟩ := (outputIndex e d).symm.surjective i
    obtain ⟨j,rfl⟩ := (outputIndex e d).symm.surjective j
    cases i <;> cases j <;> simp [padEffect, Matrix.one_apply, Matrix.sub_apply]
  rw [eq]
  exact (Matrix.posSemidef_conjTranspose_mul_self R).submatrix _

private def readout (E : Operator e) (pos : E.PosSemidef) (comp : (1-E).PosSemidef) : Instrument Bool (e+d) :=
  effectInstrument (padEffect E) (padded_pos E pos) (padded_comp E comp)

private theorem readout_effect (E : Operator e) (pos : E.PosSemidef) (comp : (1-E).PosSemidef) :
    NativeSenderOpening.readEffect (readout (d := d) E pos comp) true = padEffect E :=
  effectInstrument_read _ _ _

private theorem padded_trace (E : Operator e) (ρ : Operator (e+d)) :
    (padEffect E * ρ).trace = (E * ρ.submatrix (liveIndex e d) (liveIndex e d)).trace := by
  let A := outputIndex e d
  calc
    _ = ∑ i : Fin e ⊕ Fin d, (padEffect (d := d) E * ρ) (A.symm i) (A.symm i) :=
      (A.symm.sum_comp (fun i => (padEffect (d := d) E * ρ) i i)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [Matrix.trace, Matrix.diag]
      have live (i : Fin e) : (padEffect (d := d) E * ρ) (A.symm (.inl i)) (A.symm (.inl i)) =
          (E * ρ.submatrix (liveIndex e d) (liveIndex e d)) i i := by
        rw [Matrix.mul_apply, ← A.symm.sum_comp, Fintype.sum_sum_type]
        simp [padEffect, A, liveIndex, Matrix.mul_apply]
      have fail (i : Fin d) : (padEffect (d := d) E * ρ) (A.symm (.inr i)) (A.symm (.inr i)) = 0 := by
        rw [Matrix.mul_apply, ← A.symm.sum_comp, Fintype.sum_sum_type]
        simp [padEffect, A]
      simp only [live, fail, Finset.sum_const_zero, add_zero]

private def select (keep : Fin e → Prop) [DecidablePred keep] : Operator e :=
  Matrix.diagonal (fun i => if keep i then 1 else 0)

private theorem select_star (keep : Fin e → Prop) [DecidablePred keep] : (select keep)ᴴ = select keep := by
  rw [select, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : keep i <;> simp [h]

/-- Keep the opening labels belonging to the reached public record.
The discarded rows increase the residual rejection probability. -/
def restrict (keep : Fin e → Prop) [DecidablePred keep] : Preparation d e where
  rank := K.rank
  kraus i := select keep * K.kraus i
  residual := by
    have hi : select keep * select keep = select keep := by
      rw [select, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases h : keep i <;> simp [h]
    have comp : (1-select keep : Operator e).PosSemidef := by
      rw [select, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
      intro i
      by_cases h : keep i <;> simp [h]
    have gram (i : Fin K.rank) : (select keep * K.kraus i)ᴴ * (select keep * K.kraus i) =
        (K.kraus i)ᴴ * select keep * K.kraus i := by
      rw [Matrix.conjTranspose_mul, select_star, ← Matrix.mul_assoc, Matrix.mul_assoc (K.kraus i)ᴴ, hi]
    change (1 - ∑ i, (select keep * K.kraus i)ᴴ * (select keep * K.kraus i)).PosSemidef
    simp only [gram]
    have eq : 1 - ∑ i, (K.kraus i)ᴴ * select keep * K.kraus i =
        (1 - ∑ i, (K.kraus i)ᴴ * K.kraus i) + ∑ i, (K.kraus i)ᴴ * (1-select keep) * K.kraus i := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
      abel
    rw [eq]
    exact K.residual.add (Matrix.posSemidef_sum _ (fun i _ => comp.conjTranspose_mul_mul_same (K.kraus i)))

theorem restrict_entry (keep : Fin e → Prop) [DecidablePred keep] (ρ : Operator d) (i j : Fin e) :
    (K.restrict keep).apply ρ i j = if keep i ∧ keep j then K.apply ρ i j else 0 := by
  have eq : (K.restrict keep).apply ρ = select keep * K.apply ρ * select keep := by
    simp only [Preparation.apply, restrict, Matrix.conjTranspose_mul, select_star, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_assoc]
    rfl
  rw [eq]
  by_cases hi : keep i <;> by_cases hj : keep j <;>
    simp [select, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]

end Preparation

section Installed

open Preparation PrefixExecution
open private OwfCommit.NativeSenderOpening.abortTest from OwfCommit.Binding.NativeSenderOpening

variable (C : Circuit) (S : OpeningTest)
  (finish : Transcript → C.Control → Preparation C.memory S.dim)
  (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

/-- Keep exactly the original commit instructions. The added opening
channel and readout are taken from their physical Kraus operations. -/
def install : Circuit where
  memory := C.memory
  output := S.dim+C.memory
  Control := C.Control
  control := C.control
  initial := C.initial
  send := C.send
  prepare t c := (finish t c).channel
  bit _ _ i := Sum.elim S.bit (fun _ => false) (outputIndex S.dim C.memory i)
  witness _ _ i := Sum.elim S.witness (fun _ => []) (outputIndex S.dim C.memory i)
  distinguish _ _ := readout S.effect S.effect_pos S.effect_le_one

local notation "C₊" => install C S finish

private def rebase (p : Position C P n) : Position C₊ P n := ⟨p.tape,p.transcript,p.control,p.state⟩

private theorem step_rebase (j : ℕ) (p : Position C P n) :
    ((process C P n live).step j p).map (Option.map (rebase C S finish P n)) =
      (process C₊ P n live).step j (rebase C S finish P n p) := by
  unfold process
  rw [PMF.map_comp]
  apply congrArg (fun f => PMF.map f ((C.send j p.transcript p.control).run p.state))
  funext o
  rcases o with _ | ⟨m,c,ρ⟩
  · rfl
  · by_cases h : live (p.transcript ++ [(m,P.reply n p.tape p.transcript m)]) = true <;>
      simp [Function.comp_apply, reply, rebase, exchange, h]

/-- The real receiver tape, sender actions and all aborts are the same
after installing the terminal opening circuit. -/
theorem run_install (j : ℕ) :
    (process C₊ P n live).run j =
      ((process C P n live).run j).map (Option.map (rebase C S finish P n)) := by
  induction j with
  | zero =>
    simp only [Process.run, process, PMF.map_comp]
    rfl
  | succ j ih =>
    rw [Process.run, Process.run, PMF.map_bind, ih, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext p
    rcases p with _ | p
    · simp [Process.advance, PMF.pure_map]
    · exact (step_rebase C S finish P n live j p).symm

private def mask (b : Bool) (t : Transcript) (ρ : Operator S.dim) : Operator S.dim :=
  fun i j => if P.verify n t (S.bit i) (S.witness i) && P.verify n t (S.bit j) (S.witness j) &&
    (!b || (S.bit i == S.bit j)) then ρ i j else 0

def branchDensity (p : Option (Position C P n)) : Operator S.dim :=
  p.elim 0 (fun p => (finish p.transcript p.control).apply p.state.density)

private def branchMask (b : Bool) (p : Option (Position C P n)) : Operator S.dim :=
  p.elim 0 (fun p => mask S P n b p.transcript (branchDensity C S finish P n (some p)))

/-- The unnormalized preparation summed over the actual commit paths. -/
def preparedDensity : Operator S.dim :=
  ∑ i, (ProverResponseLaw.prefixWeight (run C P n live) (index C P n live) i) •
    branchDensity C S finish P n ((index C P n live) i).val

/-- A wire coupling expressed as an exact map of the joint execution
law transports the complete prechallenge density. -/
theorem preparedDensity_map {A : Type} {k : ℕ} (μ : PMF A) (e : Fin k ≃ μ.support)
    (f : A → Option (Position C P n)) (law : run C P n live = μ.map f) :
    preparedDensity C S finish P n live =
      ∑ j, ProverResponseLaw.prefixWeight μ e j • branchDensity C S finish P n (f (e j).val) := by
  ext i j : 1
  apply Complex.ext
  · simpa only [preparedDensity, MarkedMass.mean, Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum,
      Complex.smul_re, smul_eq_mul] using MarkedMass.mean_map μ e f law (index C P n live)
        (fun p => (branchDensity C S finish P n p i j).re)
  · simpa only [preparedDensity, MarkedMass.mean, Matrix.sum_apply, Matrix.smul_apply, Complex.im_sum,
      Complex.smul_im, smul_eq_mul] using MarkedMass.mean_map μ e f law (index C P n live)
        (fun p => (branchDensity C S finish P n p i j).im)

private theorem local_score (p : Position C P n) (b : Bool) :
    OpeningMixture.score (localTest C₊ P n (rebase C S finish P n p)) P n b =
      (S.effect * branchMask C S finish P n b (some p)).trace.re := by
  let q := rebase C S finish P n p
  let L := localTest C₊ P n q
  let challenged : Operator (S.dim+C.memory) := L.challengeState P n b
  have bit (i : Fin S.dim) : L.bit (liveIndex S.dim C.memory i) = S.bit i := by
    change Sum.elim S.bit (fun _ => false) (outputIndex S.dim C.memory ((outputIndex _ _).symm (.inl i))) = _
    simp
  have witness (i : Fin S.dim) : L.witness (liveIndex S.dim C.memory i) = S.witness i := by
    change Sum.elim S.witness (fun _ => []) (outputIndex S.dim C.memory ((outputIndex _ _).symm (.inl i))) = _
    simp
  have state (i j : Fin S.dim) : L.state (liveIndex S.dim C.memory i) (liveIndex S.dim C.memory j) =
      (finish p.transcript p.control).apply p.state.density i j :=
    channel_entry _ _ i j
  have masked : challenged.submatrix (liveIndex S.dim C.memory) (liveIndex S.dim C.memory) =
      branchMask C S finish P n b (some p) := by
    ext i j : 1
    change (L.challengeState P n b) (liveIndex S.dim C.memory i) (liveIndex S.dim C.memory j) = _
    simp only [OpeningTest.challengeState, bit, witness, state]
    rfl
  change (NativeSenderOpening.readEffect (readout (d := C.memory) S.effect S.effect_pos S.effect_le_one) true *
    challenged).trace.re = _
  rw [readout_effect, padded_trace, masked]

private theorem installed_score (b : Bool) :
    OpeningMixture.score (NativeSenderOpening.test C₊ P n live) P n b =
      MarkedMass.mean (run C P n live) (index C P n live)
        (fun p => (S.effect * branchMask C S finish P n b p).trace.re) := by
  rw [NativeSenderOpening.score_test]
  change MarkedMass.mean (run C₊ P n live) (index C₊ P n live)
    (fun p => OpeningMixture.score (endTest C₊ P n p) P n b) = _
  rw [MarkedMass.mean_map _ (index C P n live) _ (run_install C S finish P n live (P.rounds n))]
  unfold MarkedMass.mean
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rcases (index C P n live i).val with _ | p
  · have abort : OpeningMixture.score OwfCommit.NativeSenderOpening.abortTest P n b = 0 := by
      unfold OpeningMixture.score
      rw [show OwfCommit.NativeSenderOpening.abortTest.effect = 0 from rfl, Matrix.zero_mul, Matrix.trace_zero,
        Complex.zero_re]
    simpa only [Option.map_none, endTest, branchMask, Option.elim_none, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re] using abort
  · exact local_score C S finish P n p b

/-- Match the unnormalized density before the verifier's challenge.
Each component is anchored to the transcript reached by the actual
receiver interaction. The bit and witness labels and continuation effect
are installed directly from the target test. -/
structure Calibration where
  support : ∀ p : Position C P n, some p ∈ (run C P n live).support → ∀ i j,
    S.transcript i ≠ p.transcript ∨ S.transcript j ≠ p.transcript →
    branchDensity C S finish P n (some p) i j = 0
  density : ∀ i j, P.verify n (S.transcript i) (S.bit i) (S.witness i) = true →
    P.verify n (S.transcript j) (S.bit j) (S.witness j) = true →
    S.state i j = preparedDensity C S finish P n live i j

/-- Project the submitted register onto the basis labels matching the
actual receiver transcript before issuing the opening challenge. -/
def restrictToTranscript (t : Transcript) (c : C.Control) : Preparation C.memory S.dim :=
  (finish t c).restrict (fun i => S.transcript i = t)

/-- It suffices to identify entries with two verified openings in the
weighted prechallenge density. Transcript support follows from the guard. -/
theorem Calibration.ofRestrictedDensity
    (density : ∀ i j, P.verify n (S.transcript i) (S.bit i) (S.witness i) = true →
      P.verify n (S.transcript j) (S.bit j) (S.witness j) = true →
      S.state i j = preparedDensity C S (restrictToTranscript C S finish) P n live i j) :
    Calibration C S (restrictToTranscript C S finish) P n live where
  support p _ i j off := by
    change ((finish p.transcript p.control).restrict (fun x => S.transcript x = p.transcript)).apply
      p.state.density i j = 0
    rw [restrict_entry]
    exact ite_eq_right (fun h => off.elim (fun h' => h' h.1) (fun h' => h' h.2))
  density := density

/-- Both actual challenge scores agree, even when padded source
coordinates carry continuation effects but have no prepared weight. -/
theorem score (cert : Calibration C S finish P n live) (b : Bool) :
    OpeningMixture.score (NativeSenderOpening.test C₊ P n live) P n b = OpeningMixture.score S P n b := by
  let μ := run C P n live
  let e := index C P n live
  let w := ProverResponseLaw.prefixWeight μ e
  have mask_eq : S.challengeState P n b = ∑ i, w i • branchMask C S finish P n b (e i).val := by
    ext x y : 1
    simp only [OpeningTest.challengeState, Matrix.sum_apply, Matrix.smul_apply]
    split
    · rename_i check
      have valid := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1
      rw [cert.density x y valid.1 valid.2]
      simp only [preparedDensity, Matrix.sum_apply, Matrix.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      have supported := (e i).property
      rcases hi : (e i).val with _ | p
      · simp [branchDensity, branchMask]
      · by_cases hx : S.transcript x = p.transcript
        · by_cases hy : S.transcript y = p.transcript
          · have pass : (P.verify n p.transcript (S.bit x) (S.witness x) &&
                P.verify n p.transcript (S.bit y) (S.witness y) && (!b || S.bit x == S.bit y)) = true := by
              simpa only [hx, hy] using check
            simp only [branchMask, Option.elim_some, mask, ite_eq_left pass]
            rfl
          · simp [branchMask, mask, cert.support p (hi ▸ supported) x y (Or.inr hy)]
        · simp [branchMask, mask, cert.support p (hi ▸ supported) x y (Or.inl hx)]
    · rename_i check
      symm
      apply Finset.sum_eq_zero
      intro i _
      have supported := (e i).property
      rcases hi : (e i).val with _ | p
      · simp [branchMask]
      · by_cases hx : S.transcript x = p.transcript
        · by_cases hy : S.transcript y = p.transcript
          · have reject : ¬ (P.verify n p.transcript (S.bit x) (S.witness x) &&
                P.verify n p.transcript (S.bit y) (S.witness y) && (!b || S.bit x == S.bit y)) = true := by
              simpa only [hx, hy] using check
            simp only [branchMask, Option.elim_some, mask, ite_eq_right reject, smul_zero]
          · simp [branchMask, mask, cert.support p (hi ▸ supported) x y (Or.inr hy)]
        · simp [branchMask, mask, cert.support p (hi ▸ supported) x y (Or.inl hx)]
  rw [installed_score, OpeningMixture.score, mask_eq]
  simp only [MarkedMass.mean, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, Complex.smul_re, smul_eq_mul]
  rfl

end Installed

section Soundness

open ArgumentReduction Filter ChallengeSoundness GraphInteraction NativeResponseSectors ProverResponseLaw
open private OwfCommit.NativeResponseSectors.assembled_sectors from OwfCommit.Extraction.NativeResponseSectors

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R) (U : Family R) (P : BitProtocol)

/-- Repeated soundness uses the two actual opening scores. It does not
need a channel relation on zero-weight source coordinates. -/
theorem sound_of_scores (E : ExecutionModel) (slots : U.Program → ℕ → ℕ)
    (polynomial : ∀ A, ∃ k, ∀ᶠ n in atTop, slots A n ≤ (n+1)^k)
    (finite : ∀ A n, (U.generate A n).support.Finite)
    (length : ∀ A n, OpeningCircuit (round (beforeIndex U D A P n (finite A n)) (slots A n)))
    (attacker : U.Program → E.Attack)
    (scores : ∀ A, ∀ᶠ n in atTop, ∀ b,
      OpeningMixture.score (E.openingTest P (attacker A) n) P n b =
        OpeningMixture.score (length A n).val.test P n b)
    (correct : PerfectlyCorrect P) (binding : CollapseBinding E P) (A : U.Program) :
    Negligible (fun n => (U.machines.falseRuns WireSoundness.verifier).experiment D P A n true) := by
  apply NativeWireSoundness.repeated_of_oneRound D U.machines P
    (fun a n => (length a n).val.round.tests) _ _ A
  · intro a
    apply Filter.Eventually.of_forall
    intro n b
    obtain ⟨cert⟩ := OwfCommit.NativeResponseSectors.assembled_sectors
      (beforeIndex U D a P n (finite a n)) (length a n)
    exact SelectedWire.round_accept _ U.machines D a correct b (cert.packets b)
  · intro a
    apply oneRound_excess_negligible binding _ (slots a) (polynomial a) (attacker a)
    filter_upwards [scores a] with n law
    have gap : (E.openingTest P (attacker a) n).signedGap P n = (length a n).val.test.signedGap P n :=
      congrArg₂ (· - ·) (law false) (law true)
    rw [gap]
    exact (length a n).val.experiment

variable (J : Interpreter) (live : BitProtocol → ℕ → Transcript → Bool)

/-- The attack is realized by a native sequence of commit gates and its
terminal Kraus operations. Uniform synthesis identifies the interpreted
circuit; calibration is a preparation identity before the challenge. -/
structure NativeImplementation where
  slots : U.Program → ℕ → ℕ
  polynomial : ∀ A, ∃ k, ∀ᶠ n in atTop, slots A n ≤ (n+1)^k
  finite : ∀ A n, (U.generate A n).support.Finite
  length : ∀ A n, OpeningCircuit (round (beforeIndex U D A P n (finite A n)) (slots A n))
  commit : U.Program → ℕ → Circuit
  finish : ∀ A n, Transcript → (commit A n).Control → Preparation (commit A n).memory (length A n).val.test.dim
  calibrated : ∀ A, ∀ᶠ n in atTop,
    Nonempty (Calibration (commit A n) (length A n).val.test (finish A n) P n (live P n))
  attacker : U.Program → J.Program
  synthesized : ∀ A, ∀ᶠ n in atTop,
    J.circuit P (attacker A) n = install (commit A n) (length A n).val.test (finish A n)

variable {D U P J live}

theorem NativeImplementation.scores (data : NativeImplementation D U P J live) (efficient : BitProtocol → Prop)
    (A : U.Program) :
    ∀ᶠ n in atTop, ∀ b, OpeningMixture.score ((J.semantics efficient live).openingTest P (data.attacker A) n) P n b =
      OpeningMixture.score (data.length A n).val.test P n b := by
  filter_upwards [data.calibrated A, data.synthesized A] with n ⟨cert⟩ compiled b
  change OpeningMixture.score (NativeSenderOpening.test (J.circuit P (data.attacker A) n) P n (live P n)) P n b = _
  rw [compiled]
  exact score _ _ _ _ _ _ cert b

theorem NativeImplementation.sound (data : NativeImplementation D U P J live) (efficient : BitProtocol → Prop)
    (correct : PerfectlyCorrect P) (binding : CollapseBinding (J.semantics efficient live).execution P)
    (A : U.Program) :
    Negligible (fun n => (U.machines.falseRuns WireSoundness.verifier).experiment D P A n true) :=
  sound_of_scores D U P (J.semantics efficient live).execution data.slots data.polynomial data.finite data.length
    data.attacker (data.scores efficient) correct binding A

end Soundness

end
end OwfCommit.NPOpeningAttack
