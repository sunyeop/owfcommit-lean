import OwfCommit.Arguments.Graph.ProverResponseLaw
import OwfCommit.Opening.OpeningRepresentation

/-!
# From graph response registers to an opening test

Each public record selects the registers for an opening test, weighted by the trace of the
corresponding block. Under the compilation hypotheses, perfect correctness and
collapse-binding give negligible acceptance on generated false statements.
-/
namespace OwfCommit.CircuitSoundness

open Filter HamiltonianProtocol ArgumentReduction GraphInteraction ChallengeSoundness RecordedConflict Matrix
open scoped ENNReal ComplexOrder
noncomputable section

/-- The public records determine how graph openings are read from the two
    response registers. The original state determines their weights. -/
structure Registers {P n d M} (Q : ResponseMeasurement.Round P n d M) where
  blocks : ClassicalBlocks Q.accepted
  metadata : blocks.Slice → History P n d M
  route : ∀ x e, relabelGraph (metadata x).full.π (metadata x).graph e = false →
    Routing (blocks.history x (metadata x)) e
  recorded : ∀ x, (metadata x).pattern = blocks.slicePattern x
  decode : let D := blocks.data Q.rotation metadata route
    ∀ h j, D.evolved h j ≠ 0 → (Q.layout true).flag P n true j = (D.history h).accept j

def Registers.edges {P n d M} {Q : ResponseMeasurement.Round P n d M}
    (G : Registers Q) (hm : 0 < M) : NativeWireSoundness.Edges P n Q.tests M := by
  let D := G.blocks.data Q.rotation G.metadata G.route
  let prep := G.blocks.prepare Q.rotation G.metadata G.route G.recorded
  exact D.edges hm Q.accepted Q.first (Endpoint.ofPreparation prep ((Q.layout true).flag P n true)
    rfl G.decode)

structure Length (P : BitProtocol) (n M : ℕ) where
  positive : 0 < M
  dim : ℕ
  round : ResponseMeasurement.Round P n dim M
  registers : Registers round
  program : Fin M → registers.blocks.PublicKey → ControlProgram P n
  input : ∀ e x, (program e (registers.blocks.sliceKey x)).Input
  extract : ∀ e k, Fin (program e k).dim ↪ Fin dim
  extract_state : ∀ e x, (input e x).state =
    registers.blocks.sliceState x ∘ extract e (registers.blocks.sliceKey x)
  routing : ∀ e h, ((registers.edges positive).recorded e).circuit h =
    (program e (registers.blocks.sliceKey (registers.blocks.sliceIndex h))).circuit
      (input e (registers.blocks.sliceIndex h))

def Length.publicRecords {P n M} (L : Length P n M) (e : Fin M) :
    PublicHistories ((L.registers.edges L.positive).recorded e) :=
  L.registers.blocks.publicHistories L.round.rotation L.registers.metadata L.registers.route e
    (L.program e) (L.input e) (L.routing e)

/-- Measure the public record and extract the submitted registers from the
resulting conditional density. The extractor is fixed by the observed record. -/
def Length.source {P n M} (L : Length P n M) (e : Fin M)
    (k : Fin (L.publicRecords e).size) : Operator ((L.publicRecords e).program k).dim :=
  let key := L.registers.blocks.publicIndex k
  let ρ := L.registers.blocks.publicDensity key
  (↑((ρ.trace.re)⁻¹) : ℂ) • ρ.submatrix (L.extract e key) (L.extract e key)

theorem Length.source_eq {P n M} (L : Length P n M) (e : Fin M)
    (k : Fin (L.publicRecords e).size) : (L.publicRecords e).sourceDensity k = L.source e k :=
  L.registers.blocks.publicHistories_source L.round.rotation L.registers.metadata L.registers.route e
    (L.program e) (L.input e) (L.routing e) (fun key => L.extract e key) (L.extract_state e) k

private theorem trace_submatrix_le {d s : ℕ} (coord : Fin s ↪ Fin d)
    {ρ : Operator d} (positive : ρ.PosSemidef) :
    (ρ.submatrix coord coord).trace.re ≤ ρ.trace.re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Matrix.submatrix_apply]
  calc
    _ = ∑ j ∈ Finset.univ.map coord, (ρ j j).re := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      (Complex.nonneg_iff.mp (positive.diag_nonneg (i := j))).1

/-- An extraction retains at most the trace of the normalized public block. -/
theorem Length.source_trace_le_one {P n M} (L : Length P n M) (e : Fin M)
    (k : Fin (L.publicRecords e).size) : (L.source e k).trace.re ≤ 1 := by
  let key := L.registers.blocks.publicIndex k
  let ρ := L.registers.blocks.publicDensity key
  let coord := L.extract e key
  change (((↑((ρ.trace.re)⁻¹) : ℂ) • ρ.submatrix coord coord).trace).re ≤ 1
  have hp : ρ.PosSemidef := by
    unfold ρ ClassicalBlocks.publicDensity
    exact EdgeDephasing.selection_pos _ L.round.accepted.statePos
  simp only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  by_cases hz : ρ.trace.re = 0
  · simp [hz]
  · exact (mul_le_mul_of_nonneg_left (trace_submatrix_le coord hp)
      (inv_nonneg.mpr (Complex.nonneg_iff.mp hp.trace_nonneg).1)).trans_eq (inv_mul_cancel₀ hz)

def Length.publicWeight {P n M} (L : Length P n M) (e : Fin M)
    (k : Fin (L.publicRecords e).size) : ℝ :=
  (L.registers.blocks.publicDensity (L.registers.blocks.publicIndex k)).trace.re

theorem Length.publicWeight_eq {P n M} (L : Length P n M) (e : Fin M)
    (k : Fin (L.publicRecords e).size) :
    L.publicWeight e k = (L.publicRecords e).weight k := by
  let B := L.registers.blocks
  let key : Fin (Fintype.card B.PublicKey) := k
  let E : {h : Fin (Fintype.card B.Slice) // B.publicIndex.symm (B.sliceKey (B.sliceIndex h)) = key} ≃
      {x : B.Slice // B.sliceKey x = B.publicIndex key} :=
    B.sliceIndex.subtypeEquiv fun _ => B.publicIndex.symm_apply_eq
  exact (B.publicDensity_trace (B.publicIndex key)).trans
    (E.sum_comp (fun x => B.sliceWeight x.val)).symm

private theorem Length.controlledState {P n M} (L : Length P n M) (e : Fin M)
    (k : Fin (L.publicRecords e).size) :
    let Q := L.publicRecords e
    let C := (Q.program k).preparation
    (Q.mixedTest k).state = (1 / 2 : ℝ) • (C * L.source e k * Cᴴ) := by
  let Q := L.publicRecords e
  let G := Q.program k
  have hs := G.mixedState_eq (Q.input k) (Q.conditionalWeight k)
    (Q.conditionalWeight_nonneg k) (Q.conditionalWeight_mass k)
  change (Q.mixedTest k).state = (1 / 2 : ℝ) • (G.preparation * L.source e k * G.preparationᴴ)
  exact hs.trans (congrArg (fun ρ => (1 / 2 : ℝ) • (G.preparation * ρ * G.preparationᴴ))
    (L.source_eq e k))

private def Length.controlledTest {P n M} (L : Length P n M) (e : Fin M)
    (k : Fin (L.publicRecords e).size) : OpeningTest :=
  ((L.publicRecords e).program k).densityTest (L.source e k)
    ((L.controlledState e k) ▸ ((L.publicRecords e).mixedTest k).state_pos)
    ((L.controlledState e k) ▸ ((L.publicRecords e).mixedTest k).trace_le_one)

def Length.recordedTest {P n M} (L : Length P n M) (e : Fin M) : OpeningTest :=
  OpeningMixture.mix (L.controlledTest e) (L.publicWeight e)
    (fun k => L.publicWeight_eq e k ▸ (L.publicRecords e).weight_nonneg k)
    (by simpa only [L.publicWeight_eq] using (L.publicRecords e).weight_mass)

theorem Length.recordedTest_eq {P n M} (L : Length P n M) (e : Fin M) :
    L.recordedTest e = (L.publicRecords e).test := by
  let Q := L.publicRecords e
  have mix_eq (w w' : Fin Q.size → ℝ) (h : w = w')
      (hn : ∀ k, 0 ≤ w k) (hm : ∑ k, w k ≤ 1)
      (hn' : ∀ k, 0 ≤ w' k) (hm' : ∑ k, w' k ≤ 1) :
      OpeningMixture.mix (L.controlledTest e) w hn hm =
        OpeningMixture.mix (L.controlledTest e) w' hn' hm' := by
    subst w'
    rfl
  exact (mix_eq _ _ (funext (L.publicWeight_eq e)) _ _ _ _).trans
    (Q.test_eq_densityBased (L.source e) (L.source_eq e) _ _).symm

def Length.test {P n M} (L : Length P n M) : OpeningTest :=
  OpeningMixture.selectedTest L.positive L.round.accepted.coherent L.recordedTest

theorem Length.test_eq {P n M} (L : Length P n M) :
    L.test = publicTest (L.registers.edges L.positive) L.publicRecords := by
  unfold Length.test publicTest
  exact congrArg (OpeningMixture.selectedTest L.positive L.round.accepted.coherent)
    (funext L.recordedTest_eq)

theorem Length.experiment {P n M} (L : Length P n M) :
    Nonempty (EdgeExperiment L.round.tests M (L.test.signedGap P n)) := by
  rw [L.test_eq, publicTest_gap]
  exact ⟨(L.registers.edges L.positive).experiment⟩

/-- Interpretation of the local prover response instruments and the single
uniform collapse attack across lengths. The local layouts are before verification. -/
structure Compilation {K R} (D : WitnessPreservingReduction K R) (U : ProverInstruments.Family R)
    (E : ExecutionModel) (P : BitProtocol) where
  slots : U.Program → ℕ → ℕ
  polynomial : ∀ A, ∃ k, ∀ᶠ n in atTop, slots A n ≤ (n+1)^k
  run : ∀ A n, Length P n (slots A n)
  sectors : ∀ A, ∀ᶠ n in atTop, Nonempty (ProverResponseLaw.Sectors U D A P n (run A n).round)
  attacker : U.Program → E.Attack
  implements : ∀ A, ∀ᶠ n in atTop, Nonempty (OpeningRepresentation.Map (run A n).test
    (E.openingTest P (attacker A) n))

theorem Compilation.sound {K R D U E P} (L : Compilation (K := K) (R := R) D U E P)
    (correct : PerfectlyCorrect P) (binding : CollapseBinding E P) (A : U.Program) :
    Negligible (fun n => (U.machines.falseRuns WireSoundness.verifier).experiment D P A n true) := by
  apply NativeWireSoundness.repeated_of_oneRound D U.machines P
    (fun a n => (L.run a n).round.tests) _ _ A
  · intro a
    exact (L.sectors a).mono fun n ⟨S⟩ b =>
      SelectedWire.round_accept _ U.machines D a correct b (S.packets b)
  · intro a
    apply oneRound_excess_negligible binding _ (L.slots a) (L.polynomial a) (L.attacker a)
    filter_upwards [L.implements a] with n hn
    obtain ⟨enc⟩ := hn
    have he : (E.openingTest P (L.attacker a) n).signedGap P n = (L.run a n).test.signedGap P n :=
      congrArg₂ (· - ·) (enc.score P n false) (enc.score P n true)
    rw [he]
    exact (L.run a n).experiment

end
end OwfCommit.CircuitSoundness
