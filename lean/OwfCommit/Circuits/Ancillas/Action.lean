import OwfCommit.Circuits.Ancillas.Base

/-!
# Source action with a fresh work register

Sum over the final work row first, then over the classical history.
Completeness is inherited by restricting the original path identity
to the initial all-zero work column. This argument uses the adaptive
path operators directly, independently of the physical port.
-/
namespace OwfCommit.FreshAncilla

open ClassicalInteraction Matrix ProverInstruments
open CHVStartupWirePadding (pairBasis)
open CircuitDefer (Program Valid path)
open CircuitContinuation (Report)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000
set_option maxRecDepth 2500

variable {q w s r : ℕ} (A : Program (q+w) s) (ok : Valid A) (t : Bits (w+s) → Report)

theorem slice_gram (h : Bits s) (i j : Fin (2^q)) :
    (∑ u : Fin (2^w), (slice A u h)ᴴ * slice A u h) i j =
      ((path A h)ᴴ * path A h) (pairBasis q w (i,0)) (pairBasis q w (j,0)) := by
  rw [Matrix.mul_apply,← (pairBasis q w).sum_comp,Fintype.sum_prod_type_right]
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,slice,
    Matrix.submatrix_apply]

include ok in
theorem complete :
    (∑ h : Bits s, ∑ u : Fin (2^w), (slice A u h)ᴴ * slice A u h) = 1 := by
  ext i j : 1
  rw [Matrix.sum_apply]
  simp_rw [slice_gram]
  rw [← Matrix.sum_apply,CircuitDefer.complete A ok]
  simp only [Matrix.one_apply,(pairBasis q w).injective.eq_iff,Prod.mk.injEq,and_true]

include ok in
theorem complete_results :
    (∑ i : Fin (2^w * 2^s),
      (slice A (results w s i).1 (results w s i).2)ᴴ *
        slice A (results w s i).1 (results w s i).2) = 1 := by
  rw [(results w s).sum_comp (fun z => (slice A z.1 z.2)ᴴ * slice A z.1 z.2),
    Fintype.sum_prod_type_right]
  exact complete A ok

/-- The surviving memory has q qubits. The measured work register and
adaptive history can both affect the reported messages. -/
def action : Action Message (2^q) where
  outcomes := 2^w * 2^s
  instrument := {
    rank := fun _ => 1
    kraus := fun i _ => slice A (results w s i).1 (results w s i).2
    complete := by
      simp only [Finset.univ_unique,Finset.sum_singleton]
      exact complete_results A ok }
  report := fun i => t (bits (results w s i).1 (results w s i).2)

theorem report_result (u : Fin (2^w)) (h : Bits s) :
    (action A ok t).report ((results w s).symm (u,h)) = t (bits u h) := by
  simp only [action,Equiv.apply_symm_apply]

theorem branch_result (u : Fin (2^w)) (h : Bits s) (ρ : JointOperator (2^q) r) :
    (action A ok t).instrument.branch ((results w s).symm (u,h)) ρ =
      let K := extendReference (2^q) r (slice A u h)
      K * ρ * Kᴴ := by
  simp only [action,Instrument.branch,Equiv.apply_symm_apply,Finset.univ_unique,
    Finset.sum_singleton]

end
end OwfCommit.FreshAncilla
