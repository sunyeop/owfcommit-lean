import OwfCommit.Hashing.TargetReduction.FreshCycle
import OwfCommit.Recording.RepairOperations.Uniform

/-! The stopping index uses one measured fair word. Its unary decoding is bounded by the supplied number of slots. -/
namespace OwfCommit.TargetReductionFreshPick

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmBit
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable
open HonestImplementationBits (width)
open TargetReductionSchedule (Num BitCode)
open RecorderControllerCodec (cell)
open FairTapeMachine (append append_cells)
open MeasuredProgramSpec (record)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerCompose (transform thenDo)
open ResponseSamplerLocal (bind constant)
open RootCircuitPlan (steps stopped pick)
open TrialSubspace (Run)
open RootCircuitRead (singleCycle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open ProverInitializationTape (Tape)
open ProverInitializationScript (readout)
open FiniteGateSet (basis)
open WordAlgorithmSum (logTwo numEq)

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
    exact (ProverInitializationAccess.tape H.fit (H.get P) (H.get E) T).gates
  · intro Y s v a h H A _
    have T : Tape s v h := ⟨H.get K,A.count,A.data⟩
    have B := T.read H.fit (H.get E)
    apply numEq (RepairOperation.uniform_rank (fun i => power (a i))
      (fun i => (basis (w (a i))).symm (readout (w (a i)) (h i))) H.fit (H.get M) B)
    intro i
    exact congrArg Fin.val ((basis _).apply_symm_apply _)

end
end OwfCommit.TargetReductionFreshPick
