import OwfCommit.Recording.GuessCircuit.Parent
import OwfCommit.Recording.SourceMeter.Verdict
import OwfCommit.Arguments.OpeningDevices.Request
import OwfCommit.Hashing.TargetReduction.Inputs

/-! Invoke the uniform source circuit at the designated copy using the
query's measured transcript and retained classical control. -/
namespace OwfCommit.SourceMeterQuery

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open SenderMachine (Program interpreter memory)
open GuessCircuitCompile (Device Emits)
open OpeningDevice (Query Packed scale)
open TargetReductionSchedule (Num repetitions)
open HeavyInstalledEstimate (component)
open HeavySourceEstimate.Native (sourceGuessEffect)
open WordAlgorithmRelease (literal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r n L : X → ℕ} {u : X → Word} {v : Query L → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (A : Program) (sign : Bool)
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)
    (normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true)
    (i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x)))

local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "sender[" y "]" => interpreter.circuit P₀ A (n (y).x)
local notation "copy[" y "]" => i (y).x
local notation "slot[" y "]" => component I f (n (y).x) (copy[y])

include hf C W in
theorem source (R : Num r u r) (N : Num r u n)
    (J : Num r u (fun x => (i x).val)) (H : Packed r u v) :
    ∃ D : ∀ y : Query L, Device (memory A (n y.x)), Emits (scale r) v D ∧ ∀ y,
      (D y).dilation.initᴴ * (D y).dilation.accept * (D y).dilation.init =
        sourceGuessEffect I f (sender[y]) (n y.x) (normal y.x) (slot[y]) (copy[y]) sign
          y.val.1 y.val.2 := by
  have h := H.base.fit
  have M := H.base.get N
  have K := H.base.get J
  have B : Num (scale r) v (fun y => (slot[y]).val) :=
    WordAlgorithmSum.floor h K (repetitions f C W h M)
  obtain ⟨T,U⟩ := HonestSuffixCode.fields (q := fun y : Query L => y.val) h H.input
  exact GuessCircuitParent.source (f := f) (n := fun y : Query L => n y.x)
    (normal := fun y => normal y.x) (b := fun y => slot[y]) (i := fun y => copy[y])
    (t := fun y => y.val.1) (c := fun y => y.val.2) (negate := fun _ => sign)
    hf C W A h (H.base.get R) M B K T U (literal h [sign])

section LocalScore

open TrialSubspace (Same sourceAccept)
open AdaptiveTrial (Built Tagged)
open HeavySourceEstimate (estimator)
open OpeningDevice (Slot Local cost)

variable {p w m a fuel : X → ℕ}
  {z : Slot L (fun x => 2*(w x+1)+1) m a → Word}

local notation "Req" => Slot L (fun x => 2*(w x+1)+1) m a

theorem tests (D : ∀ y : Query L, Device (2^p y.x)) (E : Emits (scale r) v D)
    (H : Packed r u v) (O : Local r v z)
    (R : Num r u r) (P : Num r u p) (N : Num r u w) (F₀ : Num r u fuel) :
    ∃ B : ∀ l : Req, AdaptiveTrial.Device (p l.query.x) 1, Built (cost r) z B ∧
      ∀ l, ∃ J, Same J (estimator (D l.query).dilation (w l.query.x)) ∧
        Tagged (B l) rfl J
          (fun y _ => sourceAccept (w l.query.x) (fuel l.query.x) l.value y) := by
  have T := H.base.trans O.base
  have emit : Emits (cost r) z (fun l : Req => D l.query) :=
    ⟨O.base.get E.1,O.base.get E.2⟩
  exact SourceMeterVerdict.verdict (fun l : Req => D l.query) emit T.fit
    (T.get R) (T.get P) (T.get N) (T.get F₀) (fun l => l.value) O.value

end LocalScore

end
end OwfCommit.SourceMeterQuery
