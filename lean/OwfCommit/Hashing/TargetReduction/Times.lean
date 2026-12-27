import OwfCommit.Hashing.TargetReduction.Schedule

/-! The selected copy fixes the time of the mask, the time of the answer and the remaining transcript length. Their combination also gives the length of the two-stage execution. -/
namespace OwfCommit.TargetReductionTimes

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift index source extended)
open GateArithmeticPacket (cat)
open HonestImplementationBits (dot width)
open TwoPhaseCommitment (splitTape)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open WordAlgorithmSum (logTwo numEq)
open PendingSelection (padded)
open HonestImplementationPrograms (build)
open OrderedPublic (publicCount repetitionCount)
open TargetReductionSchedule (Num)
open PreKeyExecution (boundary)
open BranchExecution (answerAt)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : Code I) (W : WidthCode d)

local notation "S" => ProtocolGrid.schedule I.wire f

attribute [local irreducible] ProtocolGrid.schedule

variable {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}

include C W

theorem before (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Num r u (fun x => boundary S (n x) (i x)) := by
  have D := build f C W h N
  exact plus h (times h J D.span) D.first

theorem after (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Num r u (fun x => answerAt S (n x) (i x) + 1) := by
  have O := number h 1
  exact plus h (plus h (before f C W (i := i) h N J) O) O

theorem rest (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Num r u (fun x => (PublicTheorem.protocol I.wire f).rounds (n x) -
      (answerAt S (n x) (i x) + 1)) :=
  minus h (build f C W h N).total (after f C W (i := i) h N J)

theorem time {block send last : X → ℕ}
    (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (B : Num r u block) (H : Num r u send) (L : Num r u last) :
    Num r u (fun x => (boundary S (n x) (i x)+1)*block x + (block x +
      ((PublicTheorem.protocol I.wire f).rounds (n x) - (answerAt S (n x) (i x) + 1)) *
        send x + last x)) := by
  have U := times h (plus h (before f C W (i := i) h N J) (number h 1)) B
  have V := plus h B (times h (rest f C W (i := i) h N J) H)
  exact plus h U (plus h V L)

end
end OwfCommit.TargetReductionTimes
