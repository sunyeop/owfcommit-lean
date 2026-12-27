import OwfCommit.Simulation.BranchWeights.Columns
import OwfCommit.Simulation.LocalCorrectness.Projection

/-! Read the occupied path labels from the canonical physical workspace and
project its actual leading match bit before discarding the workspace. -/
namespace OwfCommit.SimulationBranchMatch

open ClassicalInteraction Matrix SimulatorCost KrausEquality RewindCircuit
open RoundSchedulePlan (Plan)
open SimulationBranchSpec (Realization finish start)
open SimulationBranchColumns (Path index amplitude success flag_index success_eq forward)
open AdaptivePath (Tree)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.SZKPhaseLayout.binary_zero from OwfCommit.Simulation.Implementation.PhaseLayout
open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation

variable {d c k t : ℕ} {W : PhysicalWorkspace.Program d}
    {P : Bits c → Plan d k}

private theorem finish_iff (u v : Fin (2^W.bits)) (a b : Fin d) :
    finish W u a = finish W v b ↔ a = b ∧ u = v := by
  change CanonicalFlagCoordinates.address (t := W.bits) (Nat.le_pow_clog Nat.one_lt_two d)
    (finProdFinEquiv (a,u)) = CanonicalFlagCoordinates.address (t := W.bits)
      (Nat.le_pow_clog Nat.one_lt_two d) (finProdFinEquiv (b,v)) ↔ _
  rw [(CanonicalFlagCoordinates.address (t := W.bits)
    (Nat.le_pow_clog Nat.one_lt_two d)).injective.eq_iff, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]

private theorem finish_entry (u v : Fin (2^W.bits)) (A : Operator d) (a b : Fin d) :
    (ProverResponseLaw.insert (finish W v) * A) (finish W u a) b =
      if u = v then A a b else 0 := by
  by_cases eq : u = v <;> simp [Matrix.mul_apply, ProverResponseLaw.insert,finish_iff,eq,ite_mul]

private theorem forward_entry (valid : W.Preserves) (u : Fin (2^W.bits)) (a b : Fin d) :
    (W.circuit valid).forward (finProdFinEquiv (a,u)) b =
      (run W.forward * ProverResponseLaw.insert (start W)) (finish W u a) b := by
  have init : (W.circuit valid).zero = 0 := OwfCommit.SZKPhaseLayout.binary_zero _
  rw [LocalSimulation.forward_entry W valid,init]
  simp only [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem matched_entry (valid : W.Preserves) (u : Fin (2^W.bits)) (a b : Fin d) :
    matchedKraus (W.circuit valid) u a b =
      if (PermutationDecoder.binary W.bits).symm u ⟨0,W.positive⟩ then
        (run W.forward * ProverResponseLaw.insert (start W)) (finish W u a) b else 0 := by
  let C := W.circuit valid
  change ((OutputChannel.discard d (2^W.bits)).kraus u * (C.M * C.forward)) a b = _
  rw [OwfCommit.InstrumentDilation.discard_slice,RewindFlags.match_projector,
    EdgeDephasing.selectionProjector,Matrix.diagonal_mul]
  change (if (PermutationDecoder.binary W.bits).symm
    (finProdFinEquiv.symm (finProdFinEquiv (a,u))).2 ⟨0,W.positive⟩ then 1 else 0) *
      (W.circuit valid).forward (finProdFinEquiv (a,u)) b = _
  rw [Equiv.symm_apply_apply,forward_entry valid]
  split <;> simp

/-- Each fine path appears exactly once. All other workspace labels carry
zero Kraus operators, including the rejected paths. -/
theorem matched (valid : W.Preserves) (R : Realization W P t) :
    matchedKraus (W.circuit valid) = Tree.padded (index R) success := by
  funext u
  change Fin (2^W.bits) at u
  ext a b : 1
  rw [matched_entry valid,forward R,Matrix.sum_apply]
  simp_rw [finish_entry]
  by_cases hit : ∃ p, index R p = u
  · obtain ⟨p,rfl⟩ := hit
    rw [Tree.padded_at,flag_index,success_eq]
    simp only [(index R).injective.eq_iff,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    split <;> rfl
  · have outside (p : Path P t) : u ≠ index R p := fun eq => hit ⟨p,eq.symm⟩
    simp [outside,Tree.padded,hit]

end
end OwfCommit.SimulationBranchMatch
