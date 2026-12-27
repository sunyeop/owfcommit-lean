import OwfCommit.Extraction.SenderMemory.Actual
import OwfCommit.Extraction.SenderMemory.Turn
import OwfCommit.Extraction.SenderMemory.Row
import OwfCommit.Extraction.SenderMemory.Repad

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

abbrev protocol (I : Index F) (f : FunctionFamily d) := PublicTheorem.protocol I.wire f
abbrev sender (I : Index F) (f : FunctionFamily d) (H : Program) (n : ℕ) :=
  interpreter.circuit (protocol I f) H n

abbrev Position (I : Index F) (f : FunctionFamily d) (H : Program) (n : ℕ) :=
  SenderCollision.Terminal (ProtocolGrid.schedule I.wire f) (ExchangeGrammar.rule I.wire f)
    (sender I f H n) n

abbrev Parsed (I : Index F) (f : FunctionFamily d) (H : Program) (n : ℕ)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (p : Position I f H n) :=
  Row (ProtocolGrid.schedule I.wire f) (ExchangeGrammar.rule I.wire f) n i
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
  phase := QueryReadout.phaseBit D
  target := chosen D positive a
  answer := answerOf D positive
  consistent := consistent D

local notation "B" => model H p D positive a pol

theorem turns (V : Bool → SenderMemoryScript.Row (width H n))
    (h : SenderMemoryTurn.Reflects (W) (M).flag pol (chosen D positive a) V) :
    ∀ b, Rotates B (V b) b := fun b => h b

def actual (blank : Fin (memory H n)) :=
  let L := implementation (protocol I f) H n
  let G := InstrumentReflection.ofUnitary (sender I f H n) (protocol I f) n p pol
    (L.implement p.transcript p.control) (L.initialized p.transcript p.control)
  rowCode D G.gates positive a ((sender I f H n).prepare p.transcript p.control) blank

end
end OwfCommit.SenderMemoryModel
