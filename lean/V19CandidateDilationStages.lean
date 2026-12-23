import V19CandidateDilationFlag

/-! The candidate column factors into preparation, the actual initialized
instrument unitary with its reference retained, and the reversible label writer. -/
namespace OwfCommit.V19CandidateDilationStages

open Matrix ClassicalInteraction ProverInstruments RewindCircuit TwoPhaseCommitment
open V19HeavyParentInstrument V19CandidateDilation V19CandidateDilationFlag V19UniformInverter
open SourceStopExecution
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19CandidateDilation.decode OwfCommit.V19CandidateDilation.systemIndex
  from V19CandidateDilation

private def blankInjection {n e w : ℕ} (h : w ≤ 2^e) : Rect w (2^(n+1+e)) :=
  V19SZKForwardLift.injection (blankPlacement h)

/-- Initialize the instrument workspace and the output wires around the
supplied joint input, leaving its reference register untouched. -/
def preparedColumnFor {n e m r : ℕ} (P : Program (Option (Bits n)) m) (ψ : OpeningSpace (m*r))
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) : Fin (2^(n+1+e)) → ℂ :=
  (blankInjection h * RewindCircuit.extend r (V19TrialDilation.init P.instrument)) *ᵥ (fun i => ψ i)

def preparedColumn {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) : Fin (2^(n+1+e)) → ℂ :=
  preparedColumnFor P (RewindCircuit.purify ρ.density ρ.positive) h

/-- The old full-space forward matrix acts on the blank-prefix sector and
acts as the identity off that sector. No path or reference is read here. -/
def paddedForwardFor {n e m r : ℕ} (P : Program (Option (Bits n)) m)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) : unitaryGroup (Fin (2^(n+1+e))) ℂ := by
  let U := (V19TrialDilation.forward P.instrument).val
  let A := RewindCircuit.extend r U
  refine ⟨V19SZKForwardLift.extend (blankPlacement h) A, mem_unitaryGroup_iff'.mpr ?_⟩
  have gram : Uᴴ * U = 1 := Unitary.coe_star_mul_self (V19TrialDilation.forward P.instrument)
  have liftGram : Aᴴ * A = 1 := by
    rw [← RewindCircuit.extend_adjoint, ← RewindCircuit.extend_mul, gram, RewindCircuit.extend_one]
  change (V19SZKForwardLift.extend (blankPlacement (n := n) h) A)ᴴ *
    V19SZKForwardLift.extend (blankPlacement (n := n) h) A = 1
  rw [V19SZKForwardLift.extend_adjoint, V19SZKForwardLift.extend_mul, liftGram, V19SZKForwardLift.extend_one]

def paddedForward {n e m : ℕ} (P : Program (Option (Bits n)) m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) : unitaryGroup (Fin (2^(n+1+e))) ℂ :=
  paddedForwardFor (r := m) P h

def labelWriterFor {n e m : ℕ} (P : Program (Option (Bits n)) m) (r : ℕ) :
    unitaryGroup (Fin (2^(n+1+e))) ℂ :=
  gate (OwfCommit.V19CandidateDilation.decode P ∘ (OwfCommit.V19CandidateDilation.systemIndex (r := r)))

def labelWriter {n e m : ℕ} (P : Program (Option (Bits n)) m) : unitaryGroup (Fin (2^(n+1+e))) ℂ :=
  labelWriterFor P m

/-- The same gate product implements the candidate isometry on every input
column, including an arbitrary state of the retained reference register. -/
theorem forward_writer_columns_for {n e m r : ℕ} (P : Program (Option (Bits n)) m)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) :
    ((labelWriterFor (e := e) P r).val * (paddedForwardFor P h).val) *
      (blankInjection h * RewindCircuit.extend r (V19TrialDilation.init P.instrument)) =
      V19SZKForwardLift.injection (placement h (OwfCommit.V19CandidateDilation.decode P ∘
        OwfCommit.V19CandidateDilation.systemIndex)) *
        RewindCircuit.extend r (InstrumentDilation.embed P.instrument) := by
  let L := (labelWriterFor (e := e) P r).val
  let B := blankInjection (n := n) h
  let A := RewindCircuit.extend r (V19TrialDilation.forward P.instrument).val
  let J := RewindCircuit.extend r (V19TrialDilation.init P.instrument)
  have forward : (paddedForwardFor P h).val * B = B * A := by
    change V19SZKForwardLift.extend (blankPlacement (n := n) h) A *
      V19SZKForwardLift.injection (blankPlacement (n := n) h) =
      V19SZKForwardLift.injection (blankPlacement (n := n) h) * A
    exact V19SZKForwardLift.extend_injection _ _
  calc
    _ = L * (((paddedForwardFor P h).val * B) * J) := by simp only [L, B, J, Matrix.mul_assoc]
    _ = (L * B) * (A * J) := by rw [forward]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show L * B = V19SZKForwardLift.injection (placement h (OwfCommit.V19CandidateDilation.decode P ∘
        OwfCommit.V19CandidateDilation.systemIndex)) from gate_injection h _, ← RewindCircuit.extend_mul,
        V19TrialDilation.forward_initialized]

theorem forward_writer_columns {n e m : ℕ} (P : Program (Option (Bits n)) m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) :
    ((labelWriter (e := e) P).val * (paddedForward P h).val) *
      (blankInjection h * RewindCircuit.extend m (V19TrialDilation.init P.instrument)) =
      V19SZKForwardLift.injection (placement h (OwfCommit.V19CandidateDilation.decode P ∘
        OwfCommit.V19CandidateDilation.systemIndex)) *
        RewindCircuit.extend m (InstrumentDilation.embed P.instrument) :=
  forward_writer_columns_for P h

theorem staged_column_for {n e m r : ℕ} (P : Program (Option (Bits n)) m) (ψ : OpeningSpace (m*r))
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) :
    ((labelWriterFor (e := e) P r).val * (paddedForwardFor P h).val) *ᵥ preparedColumnFor P ψ h =
      physicalColumnFor P ψ h := by
  rw [preparedColumnFor, Matrix.mulVec_mulVec, forward_writer_columns_for, ← Matrix.mulVec_mulVec]
  rfl

theorem staged_column {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) :
    ((labelWriter (e := e) P).val * (paddedForward P h).val) *ᵥ preparedColumn P ρ h =
      physicalColumn P ρ h :=
  staged_column_for P (RewindCircuit.purify ρ.density ρ.positive) h

theorem staged_unitary_column_for {n e m r : ℕ} (P : Program (Option (Bits n)) m) (ψ : OpeningSpace (m*r))
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) (prep : unitaryGroup (Fin (2^(n+1+e))) ℂ)
    (prepares : (fun i => prep.val i (zeroBasis (n+1+e))) = preparedColumnFor P ψ h) :
    (fun i => (labelWriterFor P r * paddedForwardFor P h * prep).val i (zeroBasis (n+1+e))) =
      physicalColumnFor P ψ h := by
  change ((labelWriterFor (e := e) P r).val * (paddedForwardFor P h).val) *ᵥ
    (fun i => prep.val i (zeroBasis (n+1+e))) = _
  rw [prepares, staged_column_for]

theorem staged_unitary_column {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) (prep : unitaryGroup (Fin (2^(n+1+e))) ℂ)
    (prepares : (fun i => prep.val i (zeroBasis (n+1+e))) = preparedColumn P ρ h) :
    (fun i => (labelWriter P * paddedForward P h * prep).val i (zeroBasis (n+1+e))) =
      physicalColumn P ρ h :=
  staged_unitary_column_for P (RewindCircuit.purify ρ.density ρ.positive) h prep prepares

/-- The supplied preparation can retain any finite reference. Its native
reduced density determines the entire candidate law, including abort. -/
theorem staged_law_of_reduced {n e m r : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (ψ : OpeningSpace (m*r))
    (same : SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity ψ) = ρ.density)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) (prep : unitaryGroup (Fin (2^(n+1+e))) ℂ)
    (prepares : (fun i => prep.val i (zeroBasis (n+1+e))) = preparedColumnFor P ψ h) :
    (Quantum.basis (Quantum.rotate (labelWriterFor P r * paddedForwardFor P h * prep) (zeroState (n+1+e)))).map
      (layout.read n (n+1+e)) = V19CHVJointOracle.labels P ρ := by
  have trace := congrArg Matrix.trace same
  rw [PurifiedReadoutLaw.reduced_pureDensity, RewindCircuit.densityOf_trace, ρ.normalized] at trace
  have normSq : ‖ψ‖^2 = 1 := by exact_mod_cast trace
  have unit : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ]
  exact unitary_law_of_reduced P ρ ψ unit same h _ (staged_unitary_column_for P ψ h prep prepares)

/-- A supplied quantum preparation needs to produce only the native input
column. The remaining ideal unitary and its exact readout are constructed. -/
theorem staged_law {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) (prep : unitaryGroup (Fin (2^(n+1+e))) ℂ)
    (prepares : (fun i => prep.val i (zeroBasis (n+1+e))) = preparedColumn P ρ h) :
    (Quantum.basis (Quantum.rotate (labelWriter P * paddedForward P h * prep) (zeroState (n+1+e)))).map
      (layout.read n (n+1+e)) = V19CHVJointOracle.labels P ρ :=
  unitary_law P ρ h _ (staged_unitary_column P ρ h prep prepares)

end
end OwfCommit.V19CandidateDilationStages
