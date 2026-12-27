import OwfCommit.OneWayness.ApproximateInverter

/-! Precision may be fixed after the inverse-polynomial threshold is
chosen. The reduction only needs the original OWF success probability;
different fixed precisions may use different uniform polynomial machines. -/
namespace OwfCommit.PrecisionInverter
open Filter PublicModelAsymptotic
open scoped ENNReal
noncomputable section

open private OwfCommit.ofReal_inversePower from OwfCommit.Commitment.MainTheorem

variable {d : ℕ → ℕ} {M : ComputationModel d} {f : FunctionFamily d} {ideal : InverterLaw d}

structure Implementation (M : ComputationModel d) (f : FunctionFamily d) (ideal : InverterLaw d) where
  machine : ℕ → M.UniformQPT
  score : ∀ t, ∀ᶠ n in atTop, (inversionProbability f ideal n).toReal ≤
    (inversionProbability f (M.run (machine t)) n).toReal + inversePower n t

def ofApproximate (S : ApproximateInverter.Implementation M ideal) :
    Implementation M f ideal where
  machine _ := S.machine
  score t := by
    filter_upwards [S.outputs,eventually_toReal_lt S.negligible t] with n close small
    have h := (abs_le.mp (ApproximateInverter.inversion_error f ideal (M.run S.machine) n _ close)).2
    linarith

theorem Implementation.oneWay (S : Implementation M f ideal) (hf : IsPostQuantumOWF M f) :
    Negligible (inversionProbability f ideal) := by
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  filter_upwards [S.score (k+1),eventually_toReal_lt (hf.oneWay (S.machine (k+1))) (k+1),
    eventually_ge_atTop 1] with n close hard hn
  let x : ℝ := ↑(n+1)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ n+1 by omega)
  have pos : 0 < x := by linarith
  have twice : 2 * inversePower n (k+1) ≤ inversePower n k := by
    change 2 * (x⁻¹)^(k+1) ≤ (x⁻¹)^k
    rw [pow_succ,← mul_assoc,← div_eq_mul_inv]
    apply (div_le_iff₀ pos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (x⁻¹)^k by positivity)]
  have sm : (inversionProbability f ideal n).toReal < inversePower n k := by linarith
  rw [← OwfCommit.ofReal_inversePower]
  exact (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top).mp
    (by rwa [ENNReal.toReal_ofReal (inverse_pos n k).le])

/-- Adjunction of scored laws used in the finite security comparison; each
adjoined law has programs in the original machine model for every precision. -/
def model (M : ComputationModel d) (f : FunctionFamily d) : ComputationModel d where
  ClassicalP := M.ClassicalP
  eval := M.eval
  UniformQPT := Σ law : InverterLaw d, Implementation M f law
  run := Sigma.fst

theorem owf_iff (M : ComputationModel d) (f : FunctionFamily d) :
    IsPostQuantumOWF (model M f) f ↔ IsPostQuantumOWF M f :=
  ⟨fun h => ⟨h.outputLength,h.computable,fun u =>
    h.oneWay ⟨M.run u,ofApproximate (ApproximateInverter.exactRun M u)⟩⟩,
    fun h => ⟨h.outputLength,h.computable,fun u => u.2.oneWay h⟩⟩

end
end OwfCommit.PrecisionInverter
