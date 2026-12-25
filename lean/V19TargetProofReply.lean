import V19TargetProofSchedule
import V19HonestProofReceiver
import V19PadProofNormalize

/-! Run the public stopping rule on arbitrary serialized sender traffic. The computed reply is used to form the exact next transcript before the same public rule checks validity. -/
namespace OwfCommit.V19TargetProofReply

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19TargetProofSchedule (Num BitCode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2300
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u m : X → Word} {t : X → Transcript}
    (hf : Secure f) (C : Code I) (W : WidthCode d)

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f

variable {z : ∀ x, Bits ((V19Grid.schedule I.wire f).copies.receiverCoins (n x))}

include hf C W

theorem wire (h : Fits r u) (N : Num r u n)
    (T : History r u t) (Z : BitCode r u z) (M : Computes r u m) :
    Computes r u (fun x => V19PrivateStopping.wire S (n x) R (z x) (t x) (m x)) := by
  have H := V19HonestProofReceiver.reply (I := I) (f := f) hf C W (n := n) (z := z) h N T Z M
  exact H

theorem extended (h : Fits r u) (N : Num r u n)
    (T : History r u t) (Z : BitCode r u z) (M : Computes r u m) :
    History r u (fun x => t x ++ [(m x,V19PrivateStopping.wire S (n x) R (z x) (t x) (m x))]) :=
  V19RoutineProofHistory.concat h T (V19RoutineProofHistory.singleton h M
    (wire hf C W (z := z) h N T Z M))

theorem valid (h : Fits r u) (N : Num r u n)
    (T : History r u t) (Z : BitCode r u z) (M : Computes r u m) :
    Bit r u (fun x => (R).valid (n x)
      (t x ++ [(m x,V19PrivateStopping.wire S (n x) R (z x) (t x) (m x))])) :=
  V19HonestProofStop.valid hf C W h N (extended hf C W (z := z) h N T Z M)

end
end OwfCommit.V19TargetProofReply
