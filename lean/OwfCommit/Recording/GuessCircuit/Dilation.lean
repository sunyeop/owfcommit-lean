import OwfCommit.Recording.GuessCircuit.Paths
import OwfCommit.Simulation.LocalCorrectness.Rows
import OwfCommit.Recording.GroupedRepair

/-! The actual reversible extension uses the gate word of the adaptive schedule and its measured match flag. -/
namespace OwfCommit.GuessCircuitDilation

open ClassicalInteraction Matrix FiniteGateSet
open MeasuredProgramPlan (Plan eval Bounded detect)
open SimulationBranchSpec (Realization)
open SimulationBranchColumns (Path index amplitude success success_eq)
open SimulationBranchTree (traces)
open MeasuredProgramPaths (pathValue)
open PhysicalReadout (Dilation)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open RewindCircuit (Circuit)
open KrausEquality (matchedKraus)
open MatchedKrausError (columns)
open GuessCircuitPaths (effect scheduled)
open private OwfCommit.GroupedRepair.gram OwfCommit.GroupedRepair.select_star from OwfCommit.Recording.GroupedRepair
open private OwfCommit.MatchedKrausError.gram from OwfCommit.Simulation.MatchedKrausError

variable {d c k t : ℕ}

theorem test_star (C : Circuit d) :
    (GroupedRepair.projector C.dilation C.matchFlag true)ᴴ =
      GroupedRepair.projector C.dilation C.matchFlag true := by
  rw [GroupedRepair.projector,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,OwfCommit.GroupedRepair.select_star,Matrix.mul_assoc]

def physical (C : Circuit d) : Dilation d where
  workspace := C.workspace
  blank := C.zero
  accept := GroupedRepair.projector C.dilation C.matchFlag true
  hermitian := test_star C
  projective := by
    simpa only [test_star C] using OwfCommit.GroupedRepair.gram C.dilation C.matchFlag true

theorem discarded (C : Circuit d) (T : RewindCircuit.Rect d (d*C.workspace)) :
    (∑ i, (C.finish.kraus i * T)ᴴ * (C.finish.kraus i * T)) = Tᴴ * T := by
  calc
    _ = Tᴴ * (∑ i, (C.finish.kraus i)ᴴ * C.finish.kraus i) * T := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [C.finish.complete,Matrix.mul_one]

theorem compressed (C : Circuit d) :
    (physical C).initᴴ * (physical C).accept * (physical C).init =
      ∑ i, (matchedKraus C i)ᴴ * matchedKraus C i := by
  have M : C.Mᴴ * C.M = C.M := by
    rw [RewindFlags.match_projector]
    ext i j : 1
    by_cases e : i = j
    · subst j
      by_cases h : C.matchFlag i = true <;> simp [EdgeDephasing.selectionProjector,
        Matrix.diagonal_conjTranspose,h]
    · simp [EdgeDephasing.selectionProjector,Matrix.diagonal_conjTranspose,e]
  change C.Zᴴ * (C.Uᴴ * C.M * C.U) * C.Z =
    ∑ i, (C.finish.kraus i * (C.M * C.forward))ᴴ * (C.finish.kraus i * (C.M * C.forward))
  rw [discarded,Matrix.conjTranspose_mul,Matrix.mul_assoc _ C.Mᴴ,
    ← Matrix.mul_assoc C.Mᴴ C.M,M]
  simp only [Circuit.forward,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem compress (W : PhysicalWorkspace.Program d) (valid : W.Preserves)
    (P : Bits c → Plan Bool d k) (R : Realization W (scheduled P) t) :
    let D := physical (W.circuit valid)
    D.initᴴ * D.accept * D.init = effect P t := by
  dsimp only
  rw [compressed,← OwfCommit.MatchedKrausError.gram,SimulationBranchMatch.matched valid R,
    LocalSimulation.occupied_gram,GuessCircuitPaths.mass]

end
end OwfCommit.GuessCircuitDilation
