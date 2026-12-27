import OwfCommit.Circuits.Gates.FiniteGateSet
import OwfCommit.Binding.FiniteFlagPhase
import OwfCommit.Simulation.Implementation.ForwardLift

/-! Exact single-control phase gates in the addressed alphabet used by
the opening prover. The scratch wire is a spectator at the end. -/
namespace OwfCommit.OpeningControlledGate

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open SZKPhaseColumns

abbrev Word (q : ℕ) := List (Step gates (2^q))

section ControlledT

variable {q : ℕ} (control target scratch : Fin q)
  (ct : control ≠ target) (cs : control ≠ scratch) (ts : target ≠ scratch)

/-- Compute the conjunction into the clean scratch wire, apply the phase
there, then uncompute. The direction bit selects T or its adjoint. -/
def controlledT (inverse : Bool := false) : Word q :=
  [stepOf (.toffoli control target scratch ct cs ts), stepOf (.t scratch) inverse,
    stepOf (.toffoli control target scratch ct cs ts)]

def controlledTRaw (inverse : Bool := false) : List RawStep :=
  [⟨.toffoli control target scratch,false⟩, ⟨.t scratch,inverse⟩,
    ⟨.toffoli control target scratch,false⟩]

@[simp] theorem controlledT_length (inverse : Bool) :
    (controlledT control target scratch ct cs ts inverse).length = 3 := rfl

@[simp] theorem decode_controlledTRaw (inverse : Bool) :
    (controlledTRaw control target scratch inverse).mapM (decodeStep q) =
      some (controlledT control target scratch ct cs ts inverse) := by
  let g : Local q := .toffoli control target scratch ct cs ts
  change [⟨g.raw,false⟩,⟨(Local.t scratch).raw,inverse⟩,⟨g.raw,false⟩].mapM (decodeStep q) = _
  simp only [List.mapM_cons,decodeStep_raw]
  rfl

noncomputable section

private def phase {q : ℕ} (wire : Fin q) (inverse : Bool) (x : Bits q) : ℂ :=
  if inverse then star (tFactor wire x) else tFactor wire x

private theorem stepT_column {q : ℕ} (wire : Fin q) (inverse : Bool) :
    step (stepOf (.t wire) inverse) = column id (fun i => phase wire inverse ((basis q).symm i)) := by
  ext i j : 1
  obtain ⟨a,rfl⟩ := (basis q).surjective i
  obtain ⟨b,rfl⟩ := (basis q).surjective j
  cases inverse
  · simpa [column, phase, Local.denote] using t_entry wire a b
  · simpa [column, phase, Local.denote] using t_adjoint_entry wire a b

private def toggle := ccxToggle control target scratch cs ts

private theorem stepCCX_column :
    step (stepOf (.toffoli control target scratch ct cs ts)) =
      column (flipPerm (toggle control target scratch cs ts)) (fun _ => 1) := rfl

local notation "F" => flipPerm (toggle control target scratch cs ts)

/-- On either value of the scratch wire the compute/uncompute leaves every
wire unchanged. Its phase is determined by the temporary scratch value. -/
theorem controlledT_entry (inverse : Bool) (after before : Bits q) :
    run (controlledT control target scratch ct cs ts inverse) (basis q after) (basis q before) =
      if after = before then
        (if xor (before scratch) (before control && before target) then
          (if inverse then star (SZKPhaseAngles.angle 1) else SZKPhaseAngles.angle 1)
        else 1)
      else 0 := by
  simp only [controlledT,run,stepCCX_column,stepT_column,column_mul,Function.comp_id,
    one_mul,mul_one]
  have undo : (F : Fin (2^q) → Fin (2^q)) ∘ F = id := by
    funext i
    obtain ⟨x,rfl⟩ := (basis q).surjective i
    simpa [flipPerm, Equiv.permCongr_apply,Function.Involutive.toPerm,Function.comp_def] using
      congrArg (basis q) ((toggle control target scratch cs ts).involutive x)
  rw [undo]
  have value : (basis q).symm (F (basis q before)) scratch =
      xor (before scratch) (before control && before target) := by
    simp [flipPerm,Equiv.permCongr_apply,Function.Involutive.toPerm,toggle,ccxToggle,
      SZKPhaseToggle.Toggle.apply,SZKPhaseToggle.update]
  by_cases same : after = before <;>
    by_cases bit : xor (before scratch) (before control && before target) = true <;>
    cases inverse <;> simp [column,phase,tFactor,value,same,bit]

def controlledTMatrix (inverse : Bool) : Operator (2^q) :=
  Matrix.diagonal fun i =>
    if (basis q).symm i control && (basis q).symm i target then
      if inverse then star (SZKPhaseAngles.angle 1) else SZKPhaseAngles.angle 1
    else 1

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

/-- The exact initialized action on any encoding into the scratch-zero
subspace, including superpositions over all other addressed wires. -/
theorem controlledT_initialized (inverse : Bool) {d : ℕ} (encoding : Fin d ↪ Fin (2^q))
    (clean : ∀ a, (basis q).symm (encoding a) scratch = false) :
    run (controlledT control target scratch ct cs ts inverse) * ProverResponseLaw.insert encoding =
      controlledTMatrix control target inverse * ProverResponseLaw.insert encoding := by
  ext i j : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.NativeResponseSectors.multiply_insert]
  obtain ⟨a,rfl⟩ := (basis q).surjective i
  obtain ⟨b,hb⟩ := (basis q).surjective (encoding j)
  have ready : b scratch = false := by simpa [← hb] using clean j
  rw [← hb,controlledT_entry]
  by_cases h : a = b
  · subst a
    simp [controlledTMatrix,ready]
  · simp [controlledTMatrix,h]

theorem controlledT_reference (inverse : Bool) {d : ℕ} (encoding : Fin d ↪ Fin (2^q))
    (clean : ∀ a, (basis q).symm (encoding a) scratch = false) (r : ℕ)
    (ρ : Operator (d*r)) :
    let prepared := RewindCircuit.extend r (ProverResponseLaw.insert encoding)
    let physical := RewindCircuit.extend r (run (controlledT control target scratch ct cs ts inverse))
    let ideal := RewindCircuit.extend r (controlledTMatrix control target inverse)
    (physical * prepared) * ρ * (physical * prepared)ᴴ =
      (ideal * prepared) * ρ * (ideal * prepared)ᴴ := by
  dsimp only
  rw [← RewindCircuit.extend_mul, ← RewindCircuit.extend_mul,
    controlledT_initialized control target scratch ct cs ts inverse encoding clean]

end
end ControlledT

section Reversible

open FiniteFlagPhase SZKPhaseToggle
open private OwfCommit.FiniteFlagPhase.execPerm_apply from OwfCommit.Binding.FiniteFlagPhase

variable {q : ℕ} (enable : Fin q) (controls : List (Fin q)) (target spare : Fin q)
  (distinct : (target::spare::enable::controls).Nodup)

/-- Lift a reversible toggle by prepending the enable bit to its controls.
This covers X, CNOT, and Toffoli. The spare may carry arbitrary data. -/
def controlledToggle : Word q :=
  reversibleWord (borrowed (enable::controls) target spare distinct)

def controlledToggleRaw : List RawStep :=
  reversibleRaw (borrowed (enable::controls) target spare distinct)

@[simp] theorem decode_controlledToggleRaw :
    (controlledToggleRaw enable controls target spare distinct).mapM (decodeStep q) =
      some (controlledToggle enable controls target spare distinct) :=
  decode_reversibleRaw _

theorem controlledToggle_length :
    (controlledToggle enable controls target spare distinct).length ≤ (controls.length+2)^3 := by
  rw [controlledToggle,reversibleWord_length]
  exact borrowed_length_le ..

theorem controlledToggle_entry (after before : Bits q) :
    run (controlledToggle enable controls target spare distinct) (basis q after) (basis q before) =
      if after = if before enable then update controls target before else before then 1 else 0 := by
  rw [controlledToggle,reversibleWord_exact]
  simp only [column,Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,
    OwfCommit.FiniteFlagPhase.execPerm_apply,borrowed_correct]
  by_cases h : before enable = true
  · simp [h,update]
  · have fixed : (update (enable::controls) target before) = before := by
      simp [h,update,Function.update_eq_self]
    simp [h,fixed]

end Reversible
end OwfCommit.OpeningControlledGate
