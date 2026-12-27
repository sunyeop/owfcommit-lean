import OwfCommit.Arguments.OpeningDevices.Request
import OwfCommit.Arguments.OpeningDevices.Target

/-! Clamping the input point does not alter any reachable schedule. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction RepairOperation TrialSubspace
open TrialSubspace.Bank (Factors up label active slotRepair)
open TrialWireValid (start live size)
open TrialWireNested (Tag both)
open TrialWireLayout (Recorded wires)
open TrialWireCompare (cost)
open TrialWireFinish (CoarseBits AcceptBit block coarseExact)
open TrialWireReport (state)
open TrialWireFinalController (Pair Terminal program)
open RecorderControllerKit (Kit)
open TrialSubspace.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open AdaptiveTrialData (Device Built Tagged)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul WordAlgorithmBit
open WordAlgorithmRelease WordAlgorithmGrowth WordAlgorithmLoop
open WordAlgorithmTable (Given)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (index lift room)
open ResponseSamplerData (Access Serves)
open GateArithmeticPacket (cat)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open MeasuredProgramSpec (record)


open HonestSuffixCode (Point point)
open MeasuredProgramPlan (Plan Bounded)
open ResponseSamplerLocal (constant bounded_constant)
open TrialWireFinalServe (Testable)
open NativeIHSource (Choice)
open ChoiceCircuitCodec (save)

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
end OwfCommit.OpeningDevice
