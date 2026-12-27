import OwfCommit.Extraction.CHV.TerminalRead

/-! A coherent dilation of the CHV terminal witness reader. The record is
retained as an output register, so distinct first observations never interfere.
The gate uses the continuation only on a valid first record with a different
label. Its definition acts on every input vector. -/
namespace OwfCommit.CHVTerminalGate

open NativeSourceInversion TerminalWitness
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.NativeSourceInversion.record_trace from OwfCommit.Extraction.NativeSourceInversion

variable (b : SourceTerminalBranch)

private def project (r : TerminalRecord b) : State (Fin b.inputs) →ₗ[ℂ] State (Fin b.inputs) where
  toFun := recordState b.experiment.first b.experiment.observation r
  map_add' x y := by
    ext i
    by_cases h : observe b.experiment.observation (b.experiment.first i) = r <;> simp [recordState,h]
  map_smul' c x := by
    ext i
    by_cases h : observe b.experiment.observation (b.experiment.first i) = r <;> simp [recordState,h]

abbrev Path := TerminalRecord b × (Fin b.inputs ⊕ Fin b.outputs)

private def later (r : TerminalRecord b) : Prop := r.valid = true ∧ b.experiment.label r.index ≠ b.target

private def amplitude (ψ : State (Fin b.inputs)) (path : Path b) : ℂ :=
  match path.2 with
  | .inl i => if later b path.1 then 0 else project b path.1 ψ i
  | .inr o => if later b path.1 then b.experiment.resume path.1 (project b path.1 ψ) o else 0

private def transform : State (Fin b.inputs) →ₗ[ℂ] State (Path b) where
  toFun ψ := WithLp.toLp 2 (amplitude b ψ)
  map_add' x y := by
    ext ⟨r,i⟩
    change amplitude b (x+y) (r,i) = amplitude b x (r,i) + amplitude b y (r,i)
    cases i <;> by_cases h : later b r <;> simp [amplitude,h]
  map_smul' c x := by
    ext ⟨r,i⟩
    change amplitude b (c • x) (r,i) = c • amplitude b x (r,i)
    cases i <;> by_cases h : later b r <;> simp [amplitude,h]

private theorem norm_square (ψ : State (Fin b.inputs)) : ‖transform b ψ‖^2 = ‖ψ‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  have row (r : TerminalRecord b) :
      ∑ i, ‖amplitude b ψ (r,i)‖^2 = ‖project b r ψ‖^2 := by
    rw [Fintype.sum_sum_type]
    by_cases h : later b r
    · simp only [amplitude,h,ite_true,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,Finset.sum_const_zero,zero_add]
      rw [← EuclideanSpace.norm_sq_eq,LinearIsometry.norm_map]
    · simp only [amplitude,h,ite_false,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,Finset.sum_const_zero,add_zero]
      rw [← EuclideanSpace.norm_sq_eq]
  change (∑ r, ∑ i, ‖amplitude b ψ (r,i)‖^2) = ‖ψ‖^2
  simp_rw [row]
  exact OwfCommit.NativeSourceInversion.record_trace {b with state := ψ}

/-- The output basis stores the observed record, an endpoint flag, and
the basis outcome on that endpoint. -/
def gate : State (Fin b.inputs) →ₗᵢ[ℂ] State (Path b) where
  toLinearMap := transform b
  norm_map' ψ := by nlinarith [norm_square b ψ,norm_nonneg (transform b ψ),norm_nonneg ψ]

private theorem gate_apply (ψ : State (Fin b.inputs)) (p : Path b) : gate b ψ p = amplitude b ψ p := rfl

def decode (p : Path b) : Option (Fin b.witnesses) :=
  if p.1.valid then
    match p.2 with
    | .inl i => if b.experiment.label p.1.index = b.target then some (b.experiment.first i).witness else none
    | .inr o => if (b.experiment.last o).valid = true ∧ b.experiment.label (b.experiment.last o).index = b.target
      then some (b.experiment.last o).witness else none
  else none

open private OwfCommit.NativeSourceInversion.lastMatch from OwfCommit.Extraction.NativeSourceInversion

/-- Measuring the output of the dilation reproduces both endpoint branches
of the original return experiment for every candidate witness. -/
theorem gate_mass (ψ : State (Fin b.inputs)) (w : Fin b.witnesses) :
    eventMass (fun p => decode b p = some w) (gate b ψ) =
      ∑ r, returnRow b r (project b r ψ) w := by
  unfold eventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_sum_type]
  simp only [gate_apply]
  by_cases valid : r.valid = true
  · by_cases first : b.experiment.label r.index = b.target
    · simp [decode,amplitude,later,valid,first,returnRow,eventMass]
    · simp only [decode,amplitude,later,valid,first,ne_eq,not_false_eq_true,and_self,ite_true,ite_false,
        reduceCtorEq,Finset.sum_const_zero,zero_add,returnRow,eventMass]
      apply Finset.sum_congr rfl
      intro o _
      by_cases ok : (b.experiment.last o).valid = true ∧ b.experiment.label (b.experiment.last o).index = b.target <;>
        simp [ok,OwfCommit.NativeSourceInversion.lastMatch]
  · simp [decode,valid,returnRow]

theorem read_law (w : Fin b.witnesses) :
    ‖b.state‖^2 * (CHVTerminalRead.basis (gate b b.state) (decode b) (some w)).toReal = returned b w := by
  rw [← (gate b).norm_map b.state,CHVTerminalRead.basis_atom,gate_mass]
  rfl

end
end OwfCommit.CHVTerminalGate
