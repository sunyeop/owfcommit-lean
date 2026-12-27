import OwfCommit.Extraction.SuccessBound.Norms
import OwfCommit.Extraction.SuccessBound.Descendants

/-! Trace accounting for the two recorded positions. The bound uses
the actual terminal observable of the same sender as the honest game. -/
namespace OwfCommit.ExtractionBoundTrace

open Matrix ClassicalInteraction ProverInstruments SourceRootReadout
open CHVJointOutput CHVSetupBound CHVGlobalPadding
open PublicHashKey OperationalPooledCHV CHVPrefixExecution
open ExtractionBoundDescendants ExtractionBoundNorms
open scoped ComplexOrder MatrixOrder
open private OwfCommit.CHVOutputOracle.Report from OwfCommit.Extraction.CHV.OutputOracle

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] nodeFintype
attribute [local irreducible] ProtocolGrid.schedule

variable {Ω : Type} [Fintype Ω]

theorem coarse_pos {R : Type} {d : ℕ} (M : Measurement R d) (accept : R → Bool) :
    (M.coarse accept).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  split
  · exact M.positive i
  · exact Matrix.PosSemidef.zero

/-- An operator bound suffices simultaneously for every mixed input. -/
theorem trace_budget {d : ℕ} (ρ : State d) (A : Ω → Operator d) {b : ℝ}
    (bound : (b • (1 : Operator d) - ∑ w, (A w)ᴴ * A w).PosSemidef) :
    ∑ w, (A w * ρ.density * (A w)ᴴ).trace.re ≤ b := by
  let D : Operator d := b • (1 : Operator d) - ∑ w, (A w)ᴴ * A w
  have factor : (CFC.sqrt D)ᴴ * CFC.sqrt D = D := by
    have h := (CFC.sqrt_nonneg D).posSemidef.1
    rw [h.eq, CFC.sqrt_mul_sqrt_self D bound.nonneg]
  have pos : 0 ≤ (D * ρ.density).trace.re := by
    rw [← factor, ← Matrix.trace_mul_cycle]
    exact (Complex.nonneg_iff.mp (ρ.positive.mul_mul_conjTranspose_same _).trace_nonneg).1
  unfold D at pos
  rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,sub_nonneg,Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, ρ.normalized] at pos
  simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Complex.real_smul,
    mul_one, Complex.ofReal_re] at pos
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
    congrArg Complex.re (Matrix.trace_mul_cycle (A i) ρ.density (A i)ᴴ))) pos

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "state₀" => selectedState X c j cut
local notation "q₀" => TreeSourceExtraction.labelWidth n (D n)
local notation "β₀" => (TreeSourceExtraction.pivots n (D n)-cut.val)
local notation "P₀" => OperationalPooledCHV.program X c j context

/-- The ordered-pair restriction is tested by the actual finite terminal
measurement. The factor from the fresh rows is obtained in Lean. -/
theorem two_record_norm (ctx : Ω → Fin contexts) (history : Ω → Transcript)
    (x y : Ω → Bits q₀) (A : Ω → Operator (registerSize state₀)) {M : ℝ}
    (bound : (M • (1 : Operator (registerSize state₀)) - ∑ w, (A w)ᴴ * A w).PosSemidef)
    (accept : Ω → Option (OwfCommit.CHVOutputOracle.Report (contexts := contexts) X) → Bool)
    (hits : ∀ w r, accept w r = true →
      x w ≠ y w ∧ reports (P₀).index (x w) (y w) r = true) :
    ‖observe (fun w => (terminalOutput X c j cut context (ctx w) (history w)).coarse (accept w))
        (state₀).density A‖^2 ≤ M * (1 / (2 : ℝ)^β₀) := by
  rw [observe_squared _ _ (fun _ => coarse_pos _ _) (state₀).positive]
  exact recorded_pair_bound X c j cut context ctx history x y _
    (fun w => (state₀).positive.mul_mul_conjTranspose_same (A w))
    (trace_budget state₀ A bound) accept hits

end
end OwfCommit.ExtractionBoundTrace
