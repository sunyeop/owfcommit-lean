import OwfCommit.Hashing.TargetReduction.Schedule
import OwfCommit.Protocol.HonestImplementation.Receiver
import OwfCommit.OneWayness.Normalization.Normalize

/-! Run the public stopping rule on arbitrary serialized sender traffic. The computed reply is used to form the exact next transcript before the same public rule checks validity. -/
namespace OwfCommit.TargetReductionReply

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open TargetReductionSchedule (Num BitCode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2300
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u m : X → Word} {t : X → Transcript}
    (hf : Secure f) (C : Code I) (W : WidthCode d)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f

variable {z : ∀ x, Bits ((ProtocolGrid.schedule I.wire f).copies.receiverCoins (n x))}

include hf C W

theorem wire (h : Fits r u) (N : Num r u n)
    (T : History r u t) (Z : BitCode r u z) (M : Computes r u m) :
    Computes r u (fun x => PrivateStopping.wire S (n x) R (z x) (t x) (m x)) := by
  have H := HonestImplementationReceiver.reply (I := I) (f := f) hf C W (n := n) (z := z) h N T Z M
  exact H

theorem extended (h : Fits r u) (N : Num r u n)
    (T : History r u t) (Z : BitCode r u z) (M : Computes r u m) :
    History r u (fun x => t x ++ [(m x,PrivateStopping.wire S (n x) R (z x) (t x) (m x))]) :=
  WordAlgorithmHistory.concat h T (WordAlgorithmHistory.singleton h M
    (wire hf C W (z := z) h N T Z M))

theorem valid (h : Fits r u) (N : Num r u n)
    (T : History r u t) (Z : BitCode r u z) (M : Computes r u m) :
    Bit r u (fun x => (R).valid (n x)
      (t x ++ [(m x,PrivateStopping.wire S (n x) R (z x) (t x) (m x))])) :=
  HonestImplementationStop.valid hf C W h N (extended hf C W (z := z) h N T Z M)

end
end OwfCommit.TargetReductionReply
