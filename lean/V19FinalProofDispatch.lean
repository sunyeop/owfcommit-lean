import V19FinalProofRequest
import V19FinalProofTarget

/-! Clamping the input point does not alter any reachable schedule. -/
namespace OwfCommit.V19FinalProof

open ClassicalInteraction V19MotionProof V19GaugeProof
open V19GaugeProof.Bank (Factors up label active slotRepair)
open V19SlotProofValid (start live size)
open V19SlotProofNested (Tag both)
open V19SlotProofLayout (Recorded wires)
open V19SlotProofCompare (cost)
open V19SlotProofFinish (CoarseBits AcceptBit block coarseExact)
open V19SlotProofReport (state)
open V19SlotProofFinalController (Pair Terminal program)
open V19RecordProofKit (Kit)
open V19GaugeProof.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open V19AdaptiveProofTrialData (Device Built Tagged)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul V19RoutineProofBit
open V19RoutineProofRelease V19RoutineProofGrowth V19RoutineProofLoop
open V19RoutineProofTable (Given)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (index lift room)
open V19ResponderProofData (Access Serves)
open V19CircuitProofPacket (cat)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep encodeStep)
open V19FlowProofSpec (record)


open V19TailProofCode (Point point)
open V19FlowProofPlan (Plan Bounded)
open V19ResponderProofLocal (constant bounded_constant)
open V19SlotProofFinalServe (Testable)
open NativeIHSource (Choice)
open V19PickProofCodec (save)

variable {X : Type} {r p j g k T m e s n b t fuel sites L : X → ℕ}
    {u : X → Word} {v : Query L → Word}
    (A : ∀ y : Query L, Table (p y.x) (j y.x) (g y.x) (k y.x)
      (T y.x) (m y.x) (e y.x) (s y.x) (n y.x) (b y.x) (t y.x) (fuel y.x))
    (pick : ∀ x, Choice (T x) (sites x) (m x))

def dispatch (x : X) (q : Point) :
    Plan (Option (Bits (n x))) (2^widthAll (p x) (j x) (g x)) (k x) :=
  if a : (point q).length ≤ L x then (A ⟨x,q,a⟩).run (pick x)
  else constant none

theorem dispatch_eq (x : X) (q : Point) (a : (point q).length ≤ L x) :
    dispatch A pick x q = (A ⟨x,q,a⟩).run (pick x) :=
  dite_eq_left a

theorem dispatch_bound (x : X) (q : Point) :
    Bounded (dispatch A pick x q) (ticks (T x) (t x) (fuel x)) := by
  unfold dispatch
  split
  · exact Table.bounded _ _
  · exact bounded_constant _ _

theorem dispatch_serves (P : Packed r u v) (H : Inputs (scale r) v A)
    (test : Testable (scale r) v (fun y => printed (n y.x) (b y.x)) (fun y => (A y).target))
    (encoded : Computes r u (fun x => save (pick x)))
    {Y : Type} {w : Y → ℕ} {a : Y → Word} (f : Y → X) (q : Y → Point)
    (U : Access r u w a f) (Q : Computes w a (fun y => point (q y)))
    (ok : ∀ y, (point (q y)).length ≤ L (f y)) :
    Serves w a (fun y => dispatch A pick (f y) (q y))
      (fun y => ticks (T (f y)) (t (f y)) (fuel (f y))) (fun _ => record) := by
  let enter := fun y => (⟨f y,q y,ok y⟩ : Query L)
  have B := (H.serves test (fun z => pick z.x) (P.base.get encoded)).pull (P.access enter U Q)
  have eq : (fun y => dispatch A pick (f y) (q y)) =
      (fun y => (A (enter y)).run (pick (f y))) := funext (fun y => dispatch_eq A pick _ _ (ok y))
  rw [eq]
  exact B

end
end OwfCommit.V19FinalProof
