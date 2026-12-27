import OwfCommit.Simulation.BranchWeights.Match
import OwfCommit.Circuits.MeasuredPrograms.Plan

/-! The basis measurement of a zero-started schedule is supported on the labelled path columns. -/
namespace OwfCommit.MeasuredProgramBasis

open ClassicalInteraction Matrix FiniteGateSet
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open scoped Classical
open MeasuredProgramPlan (Plan detect probability)
open SimulationBranchTree (traces)
open AdaptivePath (Tree)
open SimulationBranchColumns (Path amplitude history)
open scoped ComplexConjugate
open SimulatorCost
open SimulationBranchSpec (Realization finish start)
open SimulationBranchColumns (index forward)
open UniformInverter (born born_apply zeroBasis)
open CoherentSimulationPad (zeros zero)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.SimulationBranchMatch.finish_iff OwfCommit.SimulationBranchMatch.finish_entry
  from OwfCommit.Simulation.BranchWeights.Match
open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

variable {d c k t : ℕ} [NeZero d] {W : PhysicalWorkspace.Program d}
    {P : Bits c → RoundSchedulePlan.Plan d k} (R : Realization W P t)

def points : Path P t × Fin d ↪ Fin (2^W.q) where
  toFun p := finish W (index R p.1) p.2
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    obtain ⟨rfl,h⟩ := (OwfCommit.SimulationBranchMatch.finish_iff _ _ _ _).mp eq
    exact Prod.ext ((index R).injective h) rfl

theorem first (W : PhysicalWorkspace.Program d) : start W 0 = zeroBasis W.q := by
  have z : zeroBasis W.q = 0 := zero _
  rw [z]
  apply Fin.ext
  change (finProdFinEquiv ((0 : Fin d),(0 : Fin (2^W.bits)))).val = 0
  simp [finProdFinEquiv]

theorem column (i : Fin (2^W.q)) :
    run W.forward i (zeroBasis W.q) = ∑ p : Path P t,
      (ProverResponseLaw.insert (finish W (index R p)) * amplitude p) i 0 := by
  have h := congrArg (fun A : Matrix (Fin (2^W.q)) (Fin d) ℂ => A i 0) (forward R)
  simpa only [OwfCommit.NativeResponseSectors.multiply_insert,first,Matrix.sum_apply] using h

theorem hit (p : Path P t) (i : Fin d) :
    run W.forward (points R (p,i)) (zeroBasis W.q) = amplitude p i 0 := by
  rw [column R]
  change (∑ a : Path P t, (ProverResponseLaw.insert (finish W (index R a)) * amplitude a)
    (finish W (index R p) i) 0) = _
  simp only [OwfCommit.SimulationBranchMatch.finish_entry,(index R).injective.eq_iff,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem outside (i : Fin (2^W.q)) (miss : i ∉ Set.range (points R)) :
    run W.forward i (zeroBasis W.q) = 0 := by
  rw [column R]
  apply Finset.sum_eq_zero
  intro p _
  apply OwfCommit.NativeResponseSectors.insert_mul_outside
  rintro ⟨j,eq⟩
  exact miss ⟨(p,j),eq⟩

theorem taken {α : Type} (f : Fin (2^W.q) → α) (y : α) :
    ((born W.forward).map f y).toReal =
      ∑ p : Path P t, ∑ i : Fin d, if f (points R (p,i)) = y then ‖amplitude p i 0‖^2 else 0 := by
  rw [PMF.map_apply,tsum_fintype,← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (points R)))]
  · rw [Finset.sum_map,Fintype.sum_prod_type,ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro p _
      rw [ENNReal.toReal_sum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [born_apply,hit,show f (points R (p,i)) = y ↔ y = f (points R (p,i)) from eq_comm]
        split <;> simp
      · intro i _
        split
        · exact PMF.apply_ne_top _ _
        · simp
    · intro p _
      exact ENNReal.sum_ne_top.mpr fun i _ => by
        split
        · exact PMF.apply_ne_top _ _
        · simp
  · intro i _ miss
    have e : i ∉ Set.range (points R) := by
      rintro ⟨p,rfl⟩
      exact miss (Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩)
    simp [born_apply,outside R i e]

end

end OwfCommit.MeasuredProgramBasis
