import OwfCommit.Arguments.Provers.CompiledRound

/-! The repeated NP soundness argument uses the signed opening gap.
Only verified entries between different opening bits contribute to it. -/
namespace OwfCommit.NPOffDiagonal

open Matrix ClassicalInteraction ProverInstruments NativeSenderOpening NPOpeningAttack
open scoped Classical ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open private OwfCommit.NPOpeningAttack.mask OwfCommit.NPOpeningAttack.branchMask
  OwfCommit.NPOpeningAttack.installed_score from OwfCommit.Arguments.Provers.OpeningAttack

section Gap

variable (C : Circuit) (S : OpeningTest) (finish : Transcript → C.Control → Preparation C.memory S.dim)
  (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

local notation "guarded" => restrictToTranscript C S finish

private def cross (t : Transcript) (ρ : Operator S.dim) : Operator S.dim :=
  fun i j => if P.verify n t (S.bit i) (S.witness i) = true ∧
    P.verify n t (S.bit j) (S.witness j) = true ∧ S.bit i ≠ S.bit j then ρ i j else 0

private def branchCross (o : Option (Position C P n)) : Operator S.dim :=
  o.elim 0 (fun p => cross S P n p.transcript (branchDensity C S guarded P n (some p)))

private theorem branch_difference (o : Option (Position C P n)) :
    OwfCommit.NPOpeningAttack.branchMask C S guarded P n false o -
      OwfCommit.NPOpeningAttack.branchMask C S guarded P n true o = branchCross C S finish P n o := by
  cases o with
  | none => simp [OwfCommit.NPOpeningAttack.branchMask,branchCross]
  | some p =>
    ext i j : 1
    by_cases bit : S.bit i = S.bit j <;>
      cases hi : P.verify n p.transcript (S.bit i) (S.witness i) <;>
      cases hj : P.verify n p.transcript (S.bit j) (S.witness j) <;>
      simp [OwfCommit.NPOpeningAttack.branchMask, branchCross, cross, OwfCommit.NPOpeningAttack.mask,
        Matrix.sub_apply, bit, hi, hj]

private theorem branch_entry (o : Option (Position C P n)) (i j : Fin S.dim) :
    branchCross C S finish P n o i j =
      if P.verify n (S.transcript i) (S.bit i) (S.witness i) = true ∧
        P.verify n (S.transcript j) (S.bit j) (S.witness j) = true ∧ S.bit i ≠ S.bit j
      then branchDensity C S guarded P n o i j else 0 := by
  cases o with
  | none => simp [branchCross,branchDensity]
  | some p =>
    change cross S P n p.transcript ((guarded p.transcript p.control).apply p.state.density) i j = _
    by_cases hi : S.transcript i = p.transcript
    · by_cases hj : S.transcript j = p.transcript
      · simp only [cross, hi, hj, branchDensity, Option.elim_some]
      · have zero : (guarded p.transcript p.control).apply p.state.density i j = 0 := by
          simp [restrictToTranscript, Preparation.restrict_entry, hj]
        simp [cross, branchDensity, zero]
    · have zero : (guarded p.transcript p.control).apply p.state.density i j = 0 := by
        simp [restrictToTranscript, Preparation.restrict_entry, hi]
      simp [cross, branchDensity, zero]

private theorem installed_signedGap :
    (NativeSenderOpening.test (install C S guarded) P n live).signedGap P n =
      (S.effect * ∑ i, (ProverResponseLaw.prefixWeight (run C P n live) (index C P n live) i) •
        branchCross C S finish P n ((index C P n live) i).val).trace.re := by
  change OpeningMixture.score (NativeSenderOpening.test (install C S guarded) P n live) P n false -
    OpeningMixture.score (NativeSenderOpening.test (install C S guarded) P n live) P n true = _
  rw [OwfCommit.NPOpeningAttack.installed_score C S guarded P n live false,
    OwfCommit.NPOpeningAttack.installed_score C S guarded P n live true]
  simp only [MarkedMass.mean, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, Complex.smul_re, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  rw [← branch_difference C S finish P n, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

/-- The signed gap of the actual interactive sender follows from the
guarded preparation on verified cross-bit entries alone. -/
theorem signedGap
    (density : ∀ i j, P.verify n (S.transcript i) (S.bit i) (S.witness i) = true →
      P.verify n (S.transcript j) (S.bit j) (S.witness j) = true → S.bit i ≠ S.bit j →
      S.state i j = preparedDensity C S guarded P n live i j) :
    (NativeSenderOpening.test (install C S guarded) P n live).signedGap P n = S.signedGap P n := by
  have terms : (∑ i, (ProverResponseLaw.prefixWeight (run C P n live) (index C P n live) i) •
      branchCross C S finish P n ((index C P n live) i).val) = S.validCrossBitTerms P n := by
    ext i j : 1
    simp only [OpeningTest.validCrossBitTerms, Matrix.sum_apply, Matrix.smul_apply, branch_entry]
    split
    · rename_i valid
      simpa only [preparedDensity, Matrix.sum_apply, Matrix.smul_apply] using
        (density i j valid.1 valid.2.1 valid.2.2).symm
    · simp only [smul_zero, Finset.sum_const_zero]
  rw [installed_signedGap, terms, S.signedGap_eq_trace_validCrossBitTerms]

end Gap

section Round

open ArgumentReduction Filter ChallengeSoundness GraphInteraction NativeResponseSectors ProverResponseLaw
open private OwfCommit.NativeResponseSectors.assembled_sectors from OwfCommit.Extraction.NativeResponseSectors

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R) (U : Family R) (P : BitProtocol)

theorem sound_of_gap (E : ExecutionModel) (slots : U.Program → ℕ → ℕ)
    (polynomial : ∀ A, ∃ k, ∀ᶠ n in atTop, slots A n ≤ (n+1)^k)
    (finite : ∀ A n, (U.generate A n).support.Finite)
    (length : ∀ A n, OpeningCircuit (round (beforeIndex U D A P n (finite A n)) (slots A n)))
    (attacker : U.Program → E.Attack)
    (gaps : ∀ A, ∀ᶠ n in atTop,
      (E.openingTest P (attacker A) n).signedGap P n = (length A n).val.test.signedGap P n)
    (correct : PerfectlyCorrect P) (binding : CollapseBinding E P) (A : U.Program) :
    Negligible (fun n => (U.machines.falseRuns WireSoundness.verifier).experiment D P A n true) := by
  apply NativeWireSoundness.repeated_of_oneRound D U.machines P (fun a n => (length a n).val.round.tests) _ _ A
  · intro a
    apply Filter.Eventually.of_forall
    intro n b
    obtain ⟨cert⟩ := OwfCommit.NativeResponseSectors.assembled_sectors
      (beforeIndex U D a P n (finite a n)) (length a n)
    exact SelectedWire.round_accept _ U.machines D a correct b (cert.packets b)
  · intro a
    apply oneRound_excess_negligible binding _ (slots a) (polynomial a) (attacker a)
    filter_upwards [gaps a] with n gap
    rw [gap]
    exact (length a n).val.experiment

end Round

section Compiled

open ArgumentReduction Filter NPGenerator

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R) (P : BitProtocol) (U : Family R)
  (gens : U.Program → ℕ → Generator R)
  (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
  (J : Interpreter) (live : BitProtocol → ℕ → Transcript → Bool)

local notation "family" => NPGenerator.install U gens
local notation "testAt" => fun (A : U.Program) (n : ℕ) => (NPCompiledRound.opening D P U gens width A n).val.test

/-- The only comparison required of the compiled native wires before
the challenge is on verified entries between opposite opening bits. -/
structure Gates where
  commit : U.Program → ℕ → Circuit
  finish : ∀ A n, Transcript → (commit A n).Control → Preparation (commit A n).memory ((testAt) A n).dim
  entries : ∀ A, ∀ᶠ n in atTop, let S := (testAt) A n
    let guarded := restrictToTranscript (commit A n) S (finish A n)
    ∀ i j, P.verify n (S.transcript i) (S.bit i) (S.witness i) = true →
      P.verify n (S.transcript j) (S.bit j) (S.witness j) = true → S.bit i ≠ S.bit j →
      S.state i j = preparedDensity (commit A n) S guarded P n (live P n) i j
  program : U.Program → J.Program
  compiled : ∀ A, ∀ᶠ n in atTop, let S := (testAt) A n
    J.circuit P (program A) n = NPOpeningAttack.install (commit A n) S
      (restrictToTranscript (commit A n) S (finish A n))

variable {D P U gens width J live}

theorem Gates.gaps (G : Gates D P U gens width J live) (efficient : BitProtocol → Prop) (A : U.Program) :
    ∀ᶠ n in atTop, ((J.semantics efficient live).openingTest P (G.program A) n).signedGap P n =
      ((testAt) A n).signedGap P n := by
  filter_upwards [G.entries A, G.compiled A] with n entries compiled
  change (NativeSenderOpening.test (J.circuit P (G.program A) n) P n (live P n)).signedGap P n = _
  rw [compiled]
  exact signedGap (G.commit A n) ((testAt) A n) (G.finish A n) P n (live P n) entries

theorem Gates.sound (G : Gates D P U gens width J live) (efficient : BitProtocol → Prop)
    (correct : PerfectlyCorrect P) (binding : CollapseBinding (J.semantics efficient live).execution P) (A : U.Program) :
    Negligible (fun n => ((family).machines.falseRuns WireSoundness.verifier).experiment D P A n true) :=
  sound_of_gap D family P (J.semantics efficient live).execution (slots U gens D width)
    (slots_eventually_polynomial U gens D width) (fun A n => (gens A n).finite) (NPCompiledRound.opening D P U gens width)
    G.program (G.gaps efficient) correct binding A

end Compiled

end
end OwfCommit.NPOffDiagonal
