import V19EndProofActual
import V19EndProofTurn
import V19EndProofRow
import V19EndProofRepad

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

abbrev protocol (I : Index F) (f : FunctionFamily d) := V19PublicTheorem.protocol I.wire f
abbrev sender (I : Index F) (f : FunctionFamily d) (H : Program) (n : ℕ) :=
  interpreter.circuit (protocol I f) H n

abbrev Position (I : Index F) (f : FunctionFamily d) (H : Program) (n : ℕ) :=
  V19SenderCollision.Terminal (V19Grid.schedule I.wire f) (V19Abort.rule I.wire f)
    (sender I f H n) n

abbrev Parsed (I : Index F) (f : FunctionFamily d) (H : Program) (n : ℕ)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (p : Position I f H n) :=
  Row (V19Grid.schedule I.wire f) (V19Abort.rule I.wire f) n i
    (localTest (sender I f H n) (protocol I f) n p)

variable (p : Position I f H n) (D : Parsed I f H n i p)
  (positive : 1 ≤ n) (a : Bits (F.width n)) (pol : Bool)

local notation "M" => measured (protocol I f) H n p.transcript p.control
local notation "W" => readWord H n p.transcript p.control
local notation "Q" => prepareWord H n p.transcript p.control

def model : Data (width H n) (F.width n) (2^(W).env) where
  init := (W).blank
  U := rotation (W) (M).flag pol
  accepted := D.accepted
  pick := D.pick
  phase := V19ClosingProof.phaseBit D
  target := chosen D positive a
  answer := answerOf D positive
  consistent := consistent D

local notation "B" => model H p D positive a pol

theorem turns (V : Bool → V19EndProofScript.Row (width H n))
    (h : V19EndProofTurn.Reflects (W) (M).flag pol (chosen D positive a) V) :
    ∀ b, Rotates B (V b) b := fun b => h b

def actual (blank : Fin (memory H n)) :=
  let L := implementation (protocol I f) H n
  let G := V19InstrumentReflection.ofUnitary (sender I f H n) (protocol I f) n p pol
    (L.implement p.transcript p.control) (L.initialized p.transcript p.control)
  rowCode D G.gates positive a ((sender I f H n).prepare p.transcript p.control) blank

end
end OwfCommit.V19EndProofModel

