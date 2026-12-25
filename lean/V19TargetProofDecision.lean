import V19TargetProofReply
import V19TargetProofTimes
import V19TargetProofActive
import V19RecordProofChoose
import V19ResponderProofRoute

/-! Compile both one-bit stopping tests by comparing the entire reply to a singleton word. In particular an empty or overlong reply cannot pass on an active copy. -/
namespace OwfCommit.V19TargetProofDecision

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19TargetProofSchedule (Num BitCode)
open V19RoutineProofBit (byBit)
open V19RoutineProofEqual (words)
open V19HonestProofCases (yes no defaultCase)
open V19HonestProofBits (both)
open V19ResponderProofDriver (Emitted)
open NativeSenderOpening (Circuit)
open V19RecordProofCodec (Table encode)
open V19PrivateStopping (wire componentActive)
open V19ScheduledRecorder (choose)
open V19TargetProofActive (scheduled scheduled_some)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2300
attribute [local irreducible] V19Grid.schedule V19Abort.rule

def compare (agree active : Bool) (word : Word) (v : Bool) : Bool :=
  if active then decide (word = [if agree then v else !v]) else !agree

theorem positive (a : Bool) (w : Word) (v : Bool) :
    compare true a w v =
      (if a then match w with
        | [b] => decide (b = v)
        | _ => false
      else false) := by
  cases a
  · rfl
  cases w with
  | nil => simp [compare]
  | cons b t =>
    cases t with
    | nil => cases b <;> cases v <;> rfl
    | cons _ _ => simp [compare]

theorem negative (a : Bool) (w : Word) (v : Bool) :
    compare false a w v =
      (if a then match w with
        | [b] => b != v
        | _ => false
      else true) := by
  cases a
  · rfl
  cases w with
  | nil => simp [compare]
  | cons b t =>
    cases t with
    | nil => cases b <;> cases v <;> rfl
    | cons _ _ => simp [compare]

variable {X : Type} {r n slots j : X → ℕ} {u : X → Word} {t : X → Transcript}

theorem compare_code (agree : Bool) {a v : X → Bool} {w : X → Word} (h : Fits r u)
    (A : Bit r u a) (U : Computes r u w) (B : Bit r u v) :
    Bit r u (fun x => compare agree (a x) (w x) (v x)) := by
  have P : Computes r u (fun x => [if agree then v x else !(v x)]) := by
    cases agree
    · apply (byBit h B (no h) (yes h)).output
      intro x
      cases v x <;> rfl
    · exact B
  have Q := words h U P
  have D : Bit r u (fun _ => !agree) := by
    cases agree
    · exact yes h
    · exact no h
  apply (byBit h A Q D).output
  intro x
  dsimp only [compare]
  cases a x <;> rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : Secure f) (C : Code I) (W : WidthCode d)
    {D : X → Circuit}
    {e : ∀ x, Emitted (D x)
      (Table ((V19Grid.schedule I.wire f).copies.count (n x)) (slots x) (F.width (n x)))}
    {z : ∀ x, Bits ((V19Grid.schedule I.wire f).copies.receiverCoins (n x))}
    {c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f

include hf C W

theorem judge (agree : Bool) (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u (fun x => (i x).val))
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => compare agree (componentActive S (n x) (c x) (i x))
      (wire S (n x) R (z x) (t x) (e x).1)
      (choose I f (n x) (i x) (t x) (e x).1 (e x).2.2)) := by
  have G := V19TargetProofActive.componentActive f C W (c := c) (i := i) h N A J
  have H := V19TargetProofReply.wire hf C W (z := z) h N T Z M
  have B := V19TargetProofTimes.before f C W (i := i) h N J
  have L := V19RecordProofChoose.choose f C (i := i) (L := fun x => (e x).2.2) h N U J B T M E
  exact compare_code agree h G H L

end
end OwfCommit.V19TargetProofDecision
