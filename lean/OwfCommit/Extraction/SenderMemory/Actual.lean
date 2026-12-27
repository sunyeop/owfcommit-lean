import OwfCommit.Extraction.SenderMemory.Reflect
import OwfCommit.Extraction.QueryReadout.Uniform
import OwfCommit.Opening.SenderCircuit.Law

/-! Express the three row selectors and the observer sign in the basis
used by the concrete sender. -/
namespace OwfCommit.SenderMemoryActual
open ClassicalInteraction Matrix SenderMachine
open OpeningReadout PublicHashKey TwoPhaseCommitment
open SenderMemoryDilation (physicalPhase runWord)
open SenderMemoryPhysical (start)
open SenderMemoryReflect (rotation)
open QueryReadout (phaseBit phase_selected)
open EdgeDephasing (selectionProjector)
open FiniteGateSet (basis)
open RowSynthesisMoments (phase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {R : PublicStop.Rule} {n : ℕ} {i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)}
    {T : OpeningTest} (D : Row (ProtocolGrid.schedule I.wire f) R n i T)

theorem consistent (b : Bool) (j : Fin T.dim) :
    D.pick b j = (D.accepted j && (D.pick true j == b)) := by
  simp only [Row.pick]
  cases D.accepted j <;> simp

theorem product (b : Bool) :
    selectionProjector (fun j => D.pick true j == b) *
      selectionProjector (fun j => D.accepted j == true) *
      SenderMemoryReflect.diag (phaseBit D) = start D b := by
  unfold start SenderMemoryPhysical.phase
  rw [phase_selected D]
  simp only [selectionProjector,SenderMemoryReflect.diag,XorHybrid.bitPhaseMatrix,
    diagonal_mul_diagonal]
  apply congrArg diagonal
  funext j
  rw [consistent D b j]
  have aux (s a c : Bool) :
      ((if s then (1:ℂ) else 0) * if a == true then 1 else 0) * (phase c : ℂ) =
        (if a && s then 1 else 0) * ((if c then -1 else 1) * if a then 1 else 0) := by
    cases s <;> cases a <;> cases c <;> simp [phase]
  exact aux (D.pick true j == b) (D.accepted j) (phaseBit D j)

variable (P : BitProtocol) (A : Program) (n : ℕ) (t : Transcript) (c : Message)

abbrev readWord := (operation A n (.read n t c)).1
abbrev prepareWord := (operation A n (.prepare n t c)).1
abbrev measured := (describe P A n).measuredRead t c

theorem physical_sign (b : Bool) :
    SenderMemoryReflect.diag (fun j : Fin (memory A n * 2^(readWord A n t c).env) =>
      (measured P A n t c).flag (finProdFinEquiv.symm j).2 == b) =
      physicalPhase (measured P A n t c) b := by
  ext i j : 1
  simp only [physicalPhase,selectionProjector,SenderMemoryReflect.diag,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,diagonal_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    have aux (z : Bool) : (phase z : ℂ) = 1 - 2 * (if z then 1 else 0) := by
      cases z <;> norm_num [phase]
    exact aux _
  · simp [h]

theorem forward :
    SimulatorCost.run (readWord A n t c).gates = (runWord (measured P A n t c)).val := by
  change _ = SimulatorCost.run (initialized (readWord A n t c)).target
  rw [initialized_target]

theorem turned (b : Bool) :
    rotation (readWord A n t c) (measured P A n t c).flag b =
      (runWord (measured P A n t c)).valᴴ * physicalPhase (measured P A n t c) b *
      (runWord (measured P A n t c)).val := by
  unfold rotation
  rw [forward P A n t c,physical_sign P A n t c b]

end
end OwfCommit.SenderMemoryActual
