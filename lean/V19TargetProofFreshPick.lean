import V19TargetProofFreshCycle
import V19MotionProofUniform

/-! The stopping index uses one measured fair word. Its unary decoding is bounded by the supplied number of slots. -/
namespace OwfCommit.V19TargetProofFreshPick

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable
open V19HonestProofBits (width)
open V19TargetProofSchedule (Num BitCode)
open V19RecordProofCodec (cell)
open V19FairTapeMachine (append append_cells)
open V19FlowProofSpec (record)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (transform thenDo)
open V19ResponderProofLocal (bind constant)
open V19FreshProofPlan (steps stopped pick)
open V19GaugeProof (Run)
open V19FreshProofRead (singleCycle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open V19BootProofTape (Tape)
open V19BootProofScript (readout)
open V19FiniteGateSet (basis)
open V19RoutineProofSum (logTwo numEq)

variable {X : Type} {r k p w W : X → ℕ} {u : X → Word}

theorem widthCode (power : ∀ x, 2^w x = W x) (input : Fits r u) (M : Num r u W) :
    Num r u w := by
  apply numEq (logTwo input M)
  intro x
  rw [← power x,Nat.clog_pow _ _ Nat.one_lt_two]

theorem serves (power : ∀ x, 2^w x = W x) (input : Fits r u) (P : Num r u p)
    (K : Num r u k) (M : Num r u W) :
    Serves r u (fun x => pick (p x) (k x) (w x)) (fun _ => 1)
      (fun _ j => ones j.val) := by
  have E := widthCode power input M
  constructor
  · intro Y s v a h H A _
    have T : Tape s v h := ⟨H.get K,A.count,A.data⟩
    exact (V19BootProofAccess.tape H.fit (H.get P) (H.get E) T).gates
  · intro Y s v a h H A _
    have T : Tape s v h := ⟨H.get K,A.count,A.data⟩
    have B := T.read H.fit (H.get E)
    apply numEq (V19MotionProof.uniform_rank (fun i => power (a i))
      (fun i => (basis (w (a i))).symm (readout (w (a i)) (h i))) H.fit (H.get M) B)
    intro i
    exact congrArg Fin.val ((basis _).apply_symm_apply _)

end
end OwfCommit.V19TargetProofFreshPick
