import OwfCommit.Extraction.SenderMemory.Position

/-! Match the six-call plan to the physical row law, including the
canonical initialization and the final optional label. -/
namespace OwfCommit.SenderMemoryModel
open ClassicalInteraction Matrix PublicHashKey SenderMachine
open OpeningReadout TwoPhaseCommitment NativeSenderOpening
open SenderMemoryActual
open SenderMemoryRow (Data start channel keep path Rotates Checks account)
open SenderMemoryReflect (rotation)
open SenderMemoryEffects (answerOf chosen obs)
open SenderMemoryDilation (implementation operation_blank)
open SenderMemoryScript (Script)
open ResponseSamplerLink (Final)
open MeasuredProgramPlan (eval)
open UniformCollisionReadout (rowCode)
open PhysicalReadout (system)
open EdgeDephasing (selectionProjector)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (H : Program) {n : ℕ} {i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)}

variable (p : Position I f H n) (D : Parsed I f H n i p)
  (positive : 1 ≤ n) (a : Bits (F.width n)) (pol : Bool)

local notation "M" => measured (protocol I f) H n p.transcript p.control
local notation "W" => readWord H n p.transcript p.control
local notation "Q" => prepareWord H n p.transcript p.control

local notation "B" => model H p D positive a pol

theorem path_eq (b : Bool) :
    path B b = SenderMemoryPhysical.matrix D (M) pol (chosen D positive a) b := by
  have beginning : start B b = SenderMemoryPhysical.start D b := product D b
  rw [path,beginning]
  unfold channel SenderMemoryPhysical.matrix SenderMemoryPhysical.rotatedNative
  dsimp only [model]
  rw [turned]
  by_cases h : b = chosen D positive a
  · simp only [ite_eq_left h,Matrix.mul_assoc]
    rfl
  · simp only [ite_eq_right h,Matrix.one_mul]
    rfl

theorem correct (blank : Fin (memory H n)) (S : Script (width H n) (F.width n))
    (prepare : S.prepare = Q) (ok : Checks (model H p D positive a (!pol)) S) (k : ℕ) (size : account S k) :
    Final Eq (SenderMemoryScript.run S k) 6 (actual H p D positive a pol blank) := by
  intro test none
  let pre := (sender I f H n).prepare p.transcript p.control
  have laws := SenderMemoryPhysical.physical D (M)
    (0 : Fin (2^(W).env)) (!pol) (operation_blank H n (.read n p.transcript p.control))
    positive a pre blank test none
  refine laws.trans ?_
  change _ = eval _ 6 [] (obs test)
  rw [SenderMemoryRow.evaluate _ S ok size test none,prepare]
  simp only [path_eq H p D positive a (!pol)]
  exact (SenderCircuitLaw.prepare_pull (protocol I f) H n k p.transcript p.control _).symm

end
end OwfCommit.SenderMemoryModel
