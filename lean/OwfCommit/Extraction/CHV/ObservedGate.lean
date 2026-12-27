import OwfCommit.Extraction.CHV.ControlledRead

/-! Read the original pair of observed CHV outputs at the terminal call.
The first record remains in a register while its continuation runs.
The success predicate is applied only when scoring the two outputs. -/
namespace OwfCommit.CHVObservedGate
open TerminalWitness NativeSourceInversion CHVControlledRead
open scoped Classical
noncomputable section

open private OwfCommit.CHVTerminalGate.project from OwfCommit.Extraction.CHV.TerminalGate
open private OwfCommit.NativeSourceInversion.record_trace from OwfCommit.Extraction.NativeSourceInversion

variable (b : SourceTerminalBranch)
abbrev Path := TerminalRecord b × Fin b.outputs

private def transform : State (Fin b.inputs) →ₗ[ℂ] State (Path b) where
  toFun ψ := WithLp.toLp 2 fun p => b.experiment.resume p.1 (OwfCommit.CHVTerminalGate.project b p.1 ψ) p.2
  map_add' ψ φ := by
    ext ⟨r,o⟩
    exact congrArg (fun v : State (Fin b.outputs) => v o)
      (((b.experiment.resume r).toLinearMap.comp (OwfCommit.CHVTerminalGate.project b r)).map_add ψ φ)
  map_smul' c ψ := by
    ext ⟨r,o⟩
    exact congrArg (fun v : State (Fin b.outputs) => v o)
      (((b.experiment.resume r).toLinearMap.comp (OwfCommit.CHVTerminalGate.project b r)).map_smul c ψ)

def gate : State (Fin b.inputs) →ₗᵢ[ℂ] State (Path b) where
  toLinearMap := transform b
  norm_map' ψ := by
    have mass := OwfCommit.NativeSourceInversion.record_trace {b with state := ψ}
    have norm : ‖transform b ψ‖^2 = ‖ψ‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun r _ => ?_).trans mass
      change (∑ o, ‖b.experiment.resume r (OwfCommit.CHVTerminalGate.project b r ψ) o‖ ^ 2) =
        ‖recordState b.experiment.first b.experiment.observation r ψ‖^2
      rw [← EuclideanSpace.norm_sq_eq,LinearIsometry.norm_map]
      rfl
    nlinarith [norm_nonneg (transform b ψ),norm_nonneg ψ]

def accepts (p : Path b) : Prop :=
  let t := observe b.experiment.observation (b.experiment.last p.2)
  p.1.valid = true ∧ t.valid = true ∧ p.1.index ≠ t.index ∧
    ((b.experiment.label p.1.index = b.target ∧ b.experiment.good b.target p.1.observed) ∨
     (b.experiment.label t.index = b.target ∧ b.experiment.good b.target t.observed))

theorem gate_mass (ψ : State (Fin b.inputs)) :
    eventMass (accepts b) (gate b ψ) = originalSuccess b.experiment b.target ψ := by
  unfold eventMass
  rw [Fintype.sum_prod_type]
  rfl

theorem gate_mass_smul (c : ℂ) (ψ : State (Fin b.inputs)) :
    eventMass (accepts b) (gate b (c • ψ)) = ‖c‖^2 * eventMass (accepts b) (gate b ψ) := by
  rw [map_smul]
  unfold eventMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : accepts b p <;> simp [h, mul_pow]

open private OwfCommit.CHVControlledRead.piece OwfCommit.CHVControlledRead.scaled from OwfCommit.Extraction.CHV.ControlledRead
variable {Y : Type} (D : DecodedFamily Y)

/-- Different live histories are orthogonal and abort contributes no
accepted pair. This formula uses the amplitudes at the actual gate input. -/
def success (ψ : State (Input D)) : ℝ :=
  ∑ j, eventMass (accepts (D.terminal.branch j))
    (gate (D.terminal.branch j) (OwfCommit.CHVControlledRead.piece D j ψ))

theorem success_eq (P : Prepared D) : success D P.state = D.terminal.originalMass := by
  unfold success SourceTerminalFamily.originalMass
  apply Finset.sum_congr rfl
  intro j _
  rw [OwfCommit.CHVControlledRead.scaled D P j, gate_mass_smul, P.weight, gate_mass]
  rfl

end
end OwfCommit.CHVObservedGate
