import OwfCommit.Extraction.CHV.GameComposition
import OwfCommit.Extraction.CHV.PrefixExecution
import Mathlib.Analysis.Matrix.Order

/-! A single target-independent mixed sender state contains all the
native preparation outcomes, including abort. The subsequent adaptive
experiment observes exactly their unnormalized mixture. -/
namespace OwfCommit.CHVInitialMixture
open Matrix ClassicalInteraction HeavyParentInstrument CHVHistoryTrace
open scoped Classical ComplexOrder MatrixOrder Kronecker
noncomputable section

variable {X : Type} {d r : ℕ} (P : Program X d) (ρ : JointOperator d r)

def state : Block ((Fin d × Fin r) × P.Path) := blockDiagonal (fun p => P.instrument.branch p ρ)

theorem state_trace : (state P ρ).trace = ρ.trace := by
  rw [state,Matrix.trace_blockDiagonal,P.instrument.sum_branch_trace]

theorem state_pos (pos : ρ.PosSemidef) : (state P ρ).PosSemidef := by
  let K := fun p : P.Path => CFC.sqrt (P.instrument.branch p ρ)
  have gram (p : P.Path) : (K p)ᴴ * K p = P.instrument.branch p ρ := by
    rw [show (K p)ᴴ = K p from by simpa [K] using (CFC.sqrt_nonneg (P.instrument.branch p ρ)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (P.instrument.branch_pos p pos).nonneg
  have factor : (blockDiagonal K)ᴴ * blockDiagonal K = state P ρ := by
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    exact congrArg blockDiagonal (funext gram)
  rw [← factor]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem sector_eq (p : P.Path) : sector (state P ρ) p = P.instrument.branch p ρ := by
  ext i j
  simp [state,sector,Matrix.blockDiagonal]

/-- The same initialized state works for every independently supplied
target. The continuation may score any public event and keep a reference. -/
theorem continuation {O J : Type} [Fintype O] [Fintype J]
    (later : Continuation (Fin d × Fin r) P.Path O J) :
    traceHistory (globalResult later (state P ρ)) =
      ∑ p, localResult p later (P.instrument.branch p ρ) := by
  rw [adaptive_marginal]
  simp only [sector_eq]

variable {dOut : ℕ → ℕ} {F : NativeTargetHash.Family} {I : PublicHashKey.Index F}
  {f : FunctionFamily dOut} {n : ℕ} {ok : (ProtocolGrid.schedule I.wire f).normal n = true}
  {sign : Bool} {k b : ℕ}
  (N : OperationalPooledCHV.Native I f n ok sign k b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))

/-- Package the literal selected pre-IH preparation before any extractor
target is chosen. No lower bound is applied to individual mixed components. -/
def selected := state (CHVSourceInput.selectedProgram N c j)
  (N.recorder.circuit.initial.density ⊗ₖ (1 : Operator 1))

theorem selected_pos : (selected N c j).PosSemidef :=
  state_pos _ _ (N.recorder.circuit.initial.positive.kronecker Matrix.PosSemidef.one)

theorem selected_trace : (selected N c j).trace = 1 := by
  rw [selected,state_trace,Matrix.trace_kronecker,N.recorder.circuit.initial.normalized]
  simp

/-- The initialized, target-independent density in the standard finite
register used by an external sender theorem. -/
def senderState : ProverInstruments.State
    (Fintype.card ((Fin N.recorder.circuit.memory × Fin 1) × (CHVSourceInput.selectedProgram N c j).Path)) where
  density := Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (selected N c j)
  positive := (selected_pos N c j).submatrix _
  normalized := by
    change (∑ i, selected N c j ((Fintype.equivFin _).symm i) ((Fintype.equivFin _).symm i)) = 1
    rw [Equiv.sum_comp (Fintype.equivFin _).symm (fun i => selected N c j i i)]
    exact selected_trace N c j

end
end OwfCommit.CHVInitialMixture
