import OwfCommit.Extraction.CHV.StartupWirePadding
import OwfCommit.Quantum.PurifiedReadoutLaw

/-! Born weights in physical work coordinates, and the corresponding trace
formula for a pure state with a retained reference. -/
namespace OwfCommit.CHVStartupRoutingObservation

open Matrix PurifiedReadoutLaw SimulatorCost SourceRootReadout
open CHVStartupWirePadding UniformInverter
open scoped Classical ENNReal

/-- Measuring a physical word and retaining the work coordinate sums its
Born weights over all data coordinates. -/
theorem environmentBorn_apply {q e : ℕ}
    (word : List (Step FiniteGateSet.gates (2^(q+e)))) (a : Fin (2^e)) :
    ((born word).map (fun j => ((pairBasis q e).symm j).2)) a =
      ∑ i : Fin (2^q), ENNReal.ofReal (‖run word (pairBasis q e (i,a)) (zeroBasis (q+e))‖ ^ 2) := by
  rw [PMF.map_apply, tsum_fintype, ← (pairBasis q e).sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true, born_apply]

/-- Partial trace of a pure density retains its unnormalized weight,
expressed here in data and reference basis coordinates. -/
theorem reducedPure_trace_entries {d r : ℕ} (ψ : OpeningSpace (d*r)) :
    (reduced (pureDensity ψ)).trace.re =
      ∑ i : Fin d, ∑ ref : Fin r, ‖ψ (finProdFinEquiv (i,ref))‖ ^ 2 := by
  rw [reduced_trace]
  simp only [pureDensity, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ref _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

end OwfCommit.CHVStartupRoutingObservation
