import OwfCommit.Arguments.Soundness.ChallengeSoundness
import OwfCommit.Arguments.Graph.HamiltonianProtocol
import OwfCommit.Arguments.Soundness.SequentialSoundness

/-!
# From conflicting edge openings to graph soundness

The probability of accepting both answers is bounded by the sum of the edge conflict
probabilities. Given the edge tests and a uniform reduction to a selected round, collapse
binding gives negligible acceptance after repetition.
-/
namespace OwfCommit.GraphSoundness

open Filter HamiltonianProtocol ChallengeSoundness SequentialSoundness
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The fully measured graph, full answer and cycle answer are sampled together.
An absent record represents an abort. All record weights are original Born weights. -/
structure MeasuredRecordLaw (M : ℕ) where
  outcomes : ℕ
  law : PMF (Option (Fin outcomes))
  record : Fin outcomes → MeasuredRecord M

namespace MeasuredRecordLaw

variable {M : ℕ} (D : MeasuredRecordLaw M)

def eventMass (event : MeasuredRecord M → Bool) : ℝ :=
  ∑ x, if event (D.record x) = true then (D.law (some x)).toReal else 0

theorem eventMass_nonneg (event : MeasuredRecord M → Bool) : 0 ≤ D.eventMass event := by
  apply Finset.sum_nonneg
  intro x _
  split <;> positivity

def jointMass (P : BitProtocol) (n : ℕ) : ℝ := D.eventMass fun r => r.jointAccept P n

def conflictMass (P : BitProtocol) (n : ℕ) (i : Fin M) : ℝ :=
  D.eventMass fun r => r.edgeConflict P n i

theorem coverage (P : BitProtocol) (n : ℕ) :
    D.jointMass P n ≤ ∑ i, D.conflictMass P n i :=
  measuredEdgeCoverage P n D.record (fun x => (D.law (some x)).toReal)
    (fun _ => ENNReal.toReal_nonneg)

end MeasuredRecordLaw

/-- The coherent result register for the recorded branch at one padded edge.
Different histories can live in orthogonal sectors of the same space. -/
structure EdgeControl where
  dim : ℕ
  first : Submodule ℂ (OpeningSpace dim)
  opposite : Submodule ℂ (OpeningSpace dim)
  orthogonal : opposite ≤ firstᗮ
  state : OpeningSpace dim

def EdgeControl.accept (C : EdgeControl) (measureBit : Bool) : ℝ :=
  controlPlus C.first C.opposite C.state measureBit

def EdgeControl.transition (C : EdgeControl) : ℝ :=
  ‖C.opposite.starProjection C.state‖ ^ 2

theorem EdgeControl.gap (C : EdgeControl) : C.accept false - C.accept true = C.transition / 2 :=
  controlPlus_gap C.first C.opposite C.orthogonal C.state

/-- A challenge circuit and its single-edge collapse attack at one length. The
fully measured endpoint uses the same generator run, with no conditioning on
acceptance. The Born equations interpret the actual two tests of the attack. -/
structure EdgeRealization (P : BitProtocol) (n : ℕ) (T : Tests) (M : ℕ)
    (test : OpeningTest) where
  positiveSlots : 0 < M
  measured : MeasuredRecordLaw M
  hybrid : ℕ → ℝ
  first : hybrid 0 = T.joint
  last : hybrid M = measured.jointMass P n
  coherent : Fin M → Bool → ℝ
  coherentGap : ∀ i, coherent i false - coherent i true = hybrid i - hybrid (i.val + 1)
  control : Fin M → EdgeControl
  transition : ∀ i, measured.conflictMass P n i ≤ (control i).transition
  born : ∀ b, (test.effect * test.challengeState P n b).trace.re =
    (1 / 4) * ((∑ i, coherent i b) / M) + (3 / 4) * ((∑ i, (control i).accept b) / M)

def EdgeRealization.toEdgeExperiment {P n T M test} (R : EdgeRealization P n T M test) :
    EdgeExperiment T M (test.signedGap P n) where
  pos := R.positiveSlots
  hybrid := R.hybrid
  first := R.first
  last_nonneg := R.last ▸ R.measured.eventMass_nonneg (fun r => r.jointAccept P n)
  transition i := (R.control i).transition
  coverage := by
    rw [R.last]
    exact (R.measured.coverage P n).trans (Finset.sum_le_sum fun i _ => R.transition i)
  branches := by
    unfold OpeningTest.signedGap
    rw [R.born false, R.born true]
    calc
      _ = (1 / 4) * (((∑ i, R.coherent i false) - ∑ i, R.coherent i true) / M) +
          (3 / 4) * (((∑ i, (R.control i).accept false) - ∑ i, (R.control i).accept true) / M) := by ring
      _ = _ := by simp only [← Finset.sum_sub_distrib, R.coherentGap, EdgeControl.gap]

/-- Uniform program semantics for the graph generator and prover. The circuit
dilation and midpoint measurement are supplied by the first realization. The
second realization runs one selected prefix on the original generated state. -/
structure SoundnessRealization (E : ExecutionModel) (P : BitProtocol) where
  Program : Type
  Repeated : Type
  tests : Program → ℕ → Tests
  paddedEdges : Program → ℕ → ℕ
  paddedEdgesPoly : ∀ A, ∃ k : ℕ, ∀ᶠ n in atTop, paddedEdges A n ≤ (n + 1) ^ k
  collapseAttack : Program → E.Attack
  run : ∀ A, ∀ᶠ n in atTop, Nonempty (EdgeRealization P n (tests A n) (paddedEdges A n)
    (E.openingTest P (collapseAttack A) n))
  prefixRun : Repeated → ℕ → PrefixExperiment
  repeatedExperiment : Repeated → ℕ → PMF Bool
  repeatedRealization : ∀ A n, repeatedExperiment A n =
    ((prefixRun A n).trial (logSquaredRounds n - 1)).map (fun r => r.1 && r.2)
  selectProgram : Repeated → Program
  selectedRealization : ∀ A, ∀ᶠ n in atTop, (tests (selectProgram A) n).fair =
    (prefixRun A n).selectedAcceptance (logSquaredRounds n)

namespace SoundnessRealization

variable {E : ExecutionModel} {P : BitProtocol} (R : SoundnessRealization E P)

def pass (A : R.Repeated) (n : ℕ) : ℝ≥0∞ := R.repeatedExperiment A n true

private theorem bothPassed (p : PMF (Bool × Bool)) :
    (p.map (fun r => r.1 && r.2)) true = p (true, true) := by
  rw [PMF.map_apply, tsum_eq_single (true, true)]
  · simp
  · rintro ⟨a, b⟩ hn
    cases a <;> cases b <;> simp_all

theorem pass_toReal (A : R.Repeated) (n : ℕ) :
    (R.pass A n).toReal = (R.prefixRun A n).pass (logSquaredRounds n) := by
  unfold pass
  rw [R.repeatedRealization, bothPassed]
  have hround : logSquaredRounds n = logSquaredRounds n - 1 + 1 :=
    (Nat.sub_add_cancel (le_max_left 1 _)).symm
  rw [← show (R.prefixRun A n).pass (logSquaredRounds n - 1 + 1) =
    ((R.prefixRun A n).trial (logSquaredRounds n - 1) (true, true)).toReal from rfl, ← hround]

theorem oneRound_sound (binding : CollapseBinding E P) (A : R.Program) :
    Negligible (fun n => ENNReal.ofReal ((R.tests A n).fair - 1 / 2)) := by
  apply oneRound_excess_negligible binding (R.tests A) (R.paddedEdges A) (R.paddedEdgesPoly A)
    (R.collapseAttack A)
  exact (R.run A).mono fun _ ⟨r⟩ => ⟨r.toEdgeExperiment⟩

/-- Collapse binding implies negligible generator-averaged acceptance of the
actual log-squared repeated false-instance experiment. -/
theorem sound (binding : CollapseBinding E P) (A : R.Repeated) :
    Negligible (fun n => R.pass A n) := by
  have h := sequential_acceptance_negligible_logSquared (R.oneRound_sound binding)
    (R.prefixRun A) ⟨R.selectProgram A, R.selectedRealization A⟩
  refine h.congr fun n => ?_
  rw [← R.pass_toReal A n]
  exact ENNReal.ofReal_toReal ((R.repeatedExperiment A n).apply_ne_top true)

end SoundnessRealization
end
end OwfCommit.GraphSoundness
