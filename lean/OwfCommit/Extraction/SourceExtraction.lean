import OwfCommit.Opening.TerminalWitness
import OwfCommit.Extraction.HeavyTransfer
import OwfCommit.Extraction.FingerprintBound
import Mathlib.Tactic.Linarith

/-! The CHV guarantee on observed outputs, the fingerprint bound, and the
change of challenge distribution are inputs to this finite reduction. The
comparison with reading a full opening uses the actual terminal experiment.
Its uniform efficient implementation and the distribution of these histories
are supplied by the protocol reduction. -/

namespace OwfCommit

noncomputable section

open TerminalWitness
open scoped BigOperators

/-- A completed terminal history, including the external target. Abort histories
    may be omitted. The finite register sizes and label map can vary by history. -/
structure SourceTerminalBranch where
  inputs : ℕ
  outputs : ℕ
  indices : ℕ
  witnesses : ℕ
  observations : ℕ
  labels : ℕ
  experiment : Experiment (Fin inputs) (Fin outputs) (Fin indices)
    (Fin witnesses) (Fin observations) (Fin labels)
  labelInjective : Function.Injective experiment.label
  target : Fin labels
  state : State (Fin inputs)
  heavy : Fin witnesses → Prop
  weight : ℝ
  weight_nonneg : 0 ≤ weight

namespace SourceTerminalBranch

/-- The accepted observed value at the *second* endpoint, for the original target. -/
private def acceptsLast (b : SourceTerminalBranch) (o : Fin b.outputs) : Prop :=
  let e := b.experiment
  let t := observe e.observation (e.last o)
  t.valid = true ∧ e.label t.index = b.target ∧ e.good b.target t.observed

/-- Restrict success in the full-witness experiment by a property of the
    actual witness. A fingerprint need not determine this property. -/
private def restrictedRecord (b : SourceTerminalBranch) (keep : Fin b.witnesses → Prop)
    (r : Record (Fin b.indices) (Fin b.observations)) (ψ : State (Fin b.inputs)) : ℝ := by
  classical
  let e := b.experiment
  exact if r.valid = true then
    if e.label r.index = b.target then
      ∑ w, if e.good b.target (e.observation w) ∧ keep w then
        eventMass (fun i => (e.first i).witness = w) ψ else 0
    else
      eventMass (fun o => b.acceptsLast o ∧ keep (e.last o).witness) (e.resume r ψ)
  else 0

private theorem splitEvent {O : Type*} [Fintype O] (event keep : O → Prop) (ψ : State O) :
    eventMass event ψ =
      eventMass (fun o => event o ∧ keep o) ψ + eventMass (fun o => event o ∧ ¬keep o) ψ := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  by_cases he : event o <;> by_cases hk : keep o <;> simp [he, hk]

private theorem splitRecord (b : SourceTerminalBranch)
    (r : Record (Fin b.indices) (Fin b.observations)) (ψ : State (Fin b.inputs)) :
    modifiedBranch b.experiment b.target r ψ =
      b.restrictedRecord b.heavy r ψ + b.restrictedRecord (fun w => ¬b.heavy w) r ψ := by
  classical
  by_cases hv : r.valid = true
  · by_cases hm : b.experiment.label r.index = b.target
    · simp only [modifiedBranch, restrictedRecord, hv, hm, ite_true]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hg : b.experiment.good b.target (b.experiment.observation w) <;>
        by_cases hh : b.heavy w <;> simp [hg, hh]
    · simp only [modifiedBranch, restrictedRecord, hv, hm, ite_true, ite_false]
      exact splitEvent b.acceptsLast (fun o => b.heavy (b.experiment.last o).witness) _
  · simp [modifiedBranch, restrictedRecord, hv]

def observed (b : SourceTerminalBranch) : ℝ := originalSuccess b.experiment b.target b.state

def witness (b : SourceTerminalBranch) : ℝ := modifiedSuccess b.experiment b.target b.state

def restricted (b : SourceTerminalBranch) (keep : Fin b.witnesses → Prop) : ℝ :=
  ∑ r, b.restrictedRecord keep r
    (recordState b.experiment.first b.experiment.observation r b.state)

theorem witness_partition (b : SourceTerminalBranch) :
    b.witness = b.restricted b.heavy + b.restricted (fun w => ¬b.heavy w) := by
  unfold witness modifiedSuccess restricted
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => b.splitRecord r _

end SourceTerminalBranch

structure SourceTerminalFamily where
  count : ℕ
  branch : Fin count → SourceTerminalBranch
  subnormalized : ∑ j, (branch j).weight * ‖(branch j).state‖ ^ 2 ≤ 1

namespace SourceTerminalFamily

private def mass (t : SourceTerminalFamily) (score : SourceTerminalBranch → ℝ) : ℝ :=
  ∑ j, (t.branch j).weight * score (t.branch j)

def originalMass (t : SourceTerminalFamily) : ℝ := t.mass (·.observed)
def witnessMass (t : SourceTerminalFamily) : ℝ := t.mass (·.witness)
def heavyMass (t : SourceTerminalFamily) : ℝ := t.mass fun b => b.restricted b.heavy
def lightMass (t : SourceTerminalFamily) : ℝ := t.mass fun b => b.restricted (fun w => ¬b.heavy w)

theorem originalMass_le_witnessMass (t : SourceTerminalFamily) : t.originalMass ≤ t.witnessMass := by
  unfold originalMass witnessMass mass
  apply Finset.sum_le_sum
  intro j _
  let b := t.branch j
  exact mul_le_mul_of_nonneg_left
    (terminalSuccess_le b.experiment b.labelInjective b.target b.state) b.weight_nonneg

theorem witnessMass_eq (t : SourceTerminalFamily) : t.witnessMass = t.heavyMass + t.lightMass := by
  unfold witnessMass heavyMass lightMass mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [(t.branch j).witness_partition, mul_add]

end SourceTerminalFamily

/-- The ideal-to-implemented CHV loss is already included in C. The fingerprint
    bound is on *positive light* outcomes of the same family. The operational
    premises identify its heavy outcomes and the inverter's implemented run
    with the two experiments of the change-of-measure lemma.
    M is the number of IH indices, q the label length, and R the fingerprint range. -/
structure SourceExtractionAt {n d : ℕ} (f : Bits n → Bits d)
    (run : Bits d → PMF (Option (Bits n))) (pair tau floor : ℝ) where
  terminal : SourceTerminalFamily
  C : ℕ+
  M : ℕ+
  q : ℕ+
  R : ℕ+
  bucketBound : ℝ
  bucketBound_pos : 0 < bucketBound
  threshold_pos : 0 < tau
  chv : tau ≤ pair → tau ^ 2 / ((C : ℝ) * M * q ^ 2) ≤ terminal.originalMass
  fingerprint : FingerprintBudget R bucketBound
  measuredLight : terminal.lightMass ≤ fingerprint.falsePositive
  transfer : HeavyTransfer f bucketBound
  heavyOutputs : terminal.heavyMass ≤ transfer.uniformHeavyMass
  implementsInverter : ∀ y, transfer.inverterLaw y = run y
  rangeBudget : (1 : ℝ) / R ≤ (tau ^ 2 / ((C : ℝ) * M * q ^ 2) / bucketBound) / 2
  floorBudget : floor ≤ (tau ^ 2 / ((C : ℝ) * M * q ^ 2) / bucketBound) / 2

theorem SourceExtractionAt.lower {n : ℕ} {d : ℕ → ℕ} {f : FunctionFamily d}
    {run : InverterLaw d} {pair tau floor : ℝ}
    (h : SourceExtractionAt (f n) (run n) pair tau floor) (hp : tau ≤ pair) :
    floor ≤ (inversionProbability f run n).toReal := by
  have hh : tau ^ 2 / ((h.C : ℝ) * h.M * h.q ^ 2) - h.bucketBound / h.R ≤ h.terminal.heavyMass := by
    linarith only [h.chv hp, h.terminal.originalMass_le_witnessMass, h.terminal.witnessMass_eq,
      h.measuredLight, h.fingerprint.bound]
  have hgame := h.transfer.challengeSuccess_eq_inversionProbability run
    (funext fun y => (h.implementsInverter y).symm)
  have hh' := (div_le_div_of_nonneg_right (hh.trans h.heavyOutputs) h.bucketBound_pos.le).trans
    ((h.transfer.change_of_measure h.bucketBound_pos).trans_eq hgame)
  rw [sub_div] at hh'
  have cancel : h.bucketBound / h.R / h.bucketBound = 1 / (h.R : ℝ) := by
    field_simp [ne_of_gt h.bucketBound_pos]
  rw [cancel] at hh'
  linarith only [hh', h.rangeBudget, h.floorBudget]

end
end OwfCommit
