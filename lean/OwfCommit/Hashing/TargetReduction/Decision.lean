import OwfCommit.Hashing.TargetReduction.Reply
import OwfCommit.Hashing.TargetReduction.Times
import OwfCommit.Hashing.TargetReduction.Active
import OwfCommit.Recording.Controller.Choose
import OwfCommit.Recording.ResponseSampler.Route

/-! Compile both one-bit stopping tests by comparing the entire reply to a singleton word. In particular an empty or overlong reply cannot pass on an active copy. -/
namespace OwfCommit.TargetReductionDecision

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open TargetReductionSchedule (Num BitCode)
open WordAlgorithmBit (byBit)
open WordAlgorithmEqual (words)
open HonestImplementationCases (yes no defaultCase)
open HonestImplementationBits (both)
open ResponseSamplerDriver (Emitted)
open NativeSenderOpening (Circuit)
open RecorderControllerCodec (Table encode)
open PrivateStopping (wire componentActive)
open PreKeyRecorder (choose)
open TargetReductionActive (scheduled scheduled_some)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2300
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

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
      (Table ((ProtocolGrid.schedule I.wire f).copies.count (n x)) (slots x) (F.width (n x)))}
    {z : ∀ x, Bits ((ProtocolGrid.schedule I.wire f).copies.receiverCoins (n x))}
    {c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f

include hf C W

theorem judge (agree : Bool) (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u (fun x => (i x).val))
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => compare agree (componentActive S (n x) (c x) (i x))
      (wire S (n x) R (z x) (t x) (e x).1)
      (choose I f (n x) (i x) (t x) (e x).1 (e x).2.2)) := by
  have G := TargetReductionActive.componentActive f C W (c := c) (i := i) h N A J
  have H := TargetReductionReply.wire hf C W (z := z) h N T Z M
  have B := TargetReductionTimes.before f C W (i := i) h N J
  have L := RecorderControllerChoose.choose f C (i := i) (L := fun x => (e x).2.2) h N U J B T M E
  exact compare_code agree h G H L

end
end OwfCommit.TargetReductionDecision
