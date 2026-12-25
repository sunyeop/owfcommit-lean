import V19EndProofPosition

/-! Match the six-call plan to the physical row law, including the
canonical initialization and the final optional label. -/
namespace OwfCommit.V19EndProofModel
open ClassicalInteraction Matrix V19PublicKey V19UniformSender
open V19OpeningReadout TwoPhaseCommitment NativeSenderOpening
open V19EndProofActual
open V19EndProofRow (Data start channel keep path Rotates Checks account)
open V19EndProofReflect (rotation)
open V19EndProofEffects (answerOf chosen obs)
open V19EndProofDilation (implementation operation_blank)
open V19EndProofScript (Script)
open V19ResponderProofLink (Final)
open V19FlowProofPlan (eval)
open V19UniformCollisionReadout (rowCode)
open V19PhysicalReadout (system)
open EdgeDephasing (selectionProjector)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (H : Program) {n : ℕ} {i : Fin ((V19Grid.schedule I.wire f).copies.count n)}

variable (p : Position I f H n) (D : Parsed I f H n i p)
  (positive : 1 ≤ n) (a : Bits (F.width n)) (pol : Bool)

local notation "M" => measured (protocol I f) H n p.transcript p.control
local notation "W" => readWord H n p.transcript p.control
local notation "Q" => prepareWord H n p.transcript p.control

local notation "B" => model H p D positive a pol

theorem path_eq (b : Bool) :
    path B b = V19EndProofPhysical.matrix D (M) pol (chosen D positive a) b := by
  have beginning : start B b = V19EndProofPhysical.start D b := product D b
  rw [path,beginning]
  unfold channel V19EndProofPhysical.matrix V19EndProofPhysical.rotatedNative
  dsimp only [model]
  rw [turned]
  by_cases h : b = chosen D positive a
  · simp only [ite_eq_left h,Matrix.mul_assoc]
    rfl
  · simp only [ite_eq_right h,Matrix.one_mul]
    rfl

theorem correct (blank : Fin (memory H n)) (S : Script (width H n) (F.width n))
    (prepare : S.prepare = Q) (ok : Checks (model H p D positive a (!pol)) S) (k : ℕ) (size : account S k) :
    Final Eq (V19EndProofScript.run S k) 6 (actual H p D positive a pol blank) := by
  intro test none
  let pre := (sender I f H n).prepare p.transcript p.control
  have laws := V19EndProofPhysical.physical D (M)
    (0 : Fin (2^(W).env)) (!pol) (operation_blank H n (.read n p.transcript p.control))
    positive a pre blank test none
  refine laws.trans ?_
  change _ = eval _ 6 [] (obs test)
  rw [V19EndProofRow.evaluate _ S ok size test none,prepare]
  simp only [path_eq H p D positive a (!pol)]
  exact (V19SendProofLaw.prepare_pull (protocol I f) H n k p.transcript p.control _).symm

end
end OwfCommit.V19EndProofModel
