import OwfCommit.Recording.Controller.Clock
import OwfCommit.Recording.Controller.Plan
import OwfCommit.Recording.ResponseSampler.Compose

/-! Uniform classical control for both recording stages. Inactive clocks
return the existing table, and active clocks modify only the selected row. -/
namespace OwfCommit.RecorderControllerServe

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmBit WordAlgorithmChoose
open GateArithmeticPacket (cat)
open MeasuredProgramPlan (Plan Bounded)
open ResponseSamplerData ResponseSamplerCompose
open HonestImplementationCases (byTest)
open PublicHashKey IndexedWireHash RecorderControllerCodec RecorderControllerErase
open FairTapeMachine (WidthCode)
open TargetReductionMatrix (Num)
open ResponseSamplerLocal (constant)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def opt {α : Type} (enc : α → Word) : Option α → Word
  | none => [false]
  | some x => true :: enc x

variable {X : Type} {r D k t : X → ℕ} {u : X → Word} {α : X → Type}

theorem byFlag (P : ∀ x, Plan (α x) (D x) (k x)) {enc : ∀ x, α x → Word}
    {flag : X → Bool} (F : Computes r u (fun x => [flag x]))
    (piece : ∀ {Y : Type} (p : Y → X) (b : Bool), (∀ y, flag (p y) = b) →
      Serves (fun y => r (p y)) (fun y => u (p y)) (fun y => P (p y))
        (fun y => t (p y)) (fun y => enc (p y))) :
    Serves r u P t enc := by
  constructor
  · intro Y s v a h access slots length
    apply byTest access.fit (access.get F)
    all_goals
      intro Z q H
      let p := fun z => a (q z)
      exact (piece p _ H).command id (fun z => h (q z))
        ⟨access.fit.restrict q,access.scale.restrict q,access.read.restrict q⟩
        (slots.restrict q) (fun z => length (q z))
  · intro Y s v a h access slots length
    apply byTest access.fit (access.get F)
    all_goals
      intro Z q H
      let p := fun z => a (q z)
      exact (piece p _ H).output id (fun z => h (q z))
        ⟨access.fit.restrict q,access.scale.restrict q,access.read.restrict q⟩
        (slots.restrict q) (fun z => length (q z))

theorem dispatch {cnt : X → ℕ} {enc : ∀ x, α x → Word}
    (P : ∀ x, Plan (α x) (D x) (k x)) (site : ∀ x, Option (Fin (cnt x)))
    (flag : Computes r u (fun x => [(site x).isSome]))
    (addr : Num r u (fun x => ((site x).map Fin.val).getD 0))
    (fallback : ∀ x, α x) (read : Computes r u (fun x => enc x (fallback x)))
    (off : ∀ x, site x = none → P x = constant (fallback x))
    (active : ∀ {Y : Type} (p : Y → X) (i : ∀ y, Fin (cnt (p y))),
      (∀ y, site (p y) = some (i y)) →
      Num (fun y => r (p y)) (fun y => u (p y)) (fun y => (i y).val) →
      Serves (fun y => r (p y)) (fun y => u (p y)) (fun y => P (p y))
        (fun y => t (p y)) (fun y => enc (p y))) :
    Serves r u P t enc := by
  apply byFlag P flag
  intro Y p b present
  cases b with
  | false =>
    have h : (fun y => P (p y)) = (fun y => constant (d := D (p y)) (k := k (p y)) (fallback (p y))) := by
      funext y
      exact off _ (by simpa using present y)
    rw [h]
    exact fixed (v := fun y => fallback (p y)) (read.restrict p)
  | true =>
    choose i e using fun y => Option.isSome_iff_exists.mp (present y)
    exact active p i e (WordAlgorithmSum.numEq (addr.restrict p) fun y => by simp [e y])

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n j : X → ℕ} {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool} (Q : ∀ x, PublicModel.Recorder I f (n x) (normal x) (sign x))
  (c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1))
  (L : ∀ x, Lists (Q x))
  (C : Code I) (W : WidthCode d)
local notation "S" => ProtocolGrid.schedule I.wire f

include C W

theorem capture (P : ∀ x, Fin ((S).copies.count (n x)) → Plan Bool (D x) (k x))
    (input : Fits r u) (N : Num r u n) (J : Num r u j) (B : Num r u (fun x => (c x).val))
    (E : Computes r u (fun x => encode (L x)))
    (live : ∀ {Y : Type} (p : Y → X) (i : ∀ y, Fin ((S).copies.count (n (p y)))),
      (∀ y, sourceSite (I := I) (f := f) (normal := normal (p y)) (c (p y)) (j (p y)) = some (i y)) →
      Num (fun y => r (p y)) (fun y => u (p y)) (fun y => (i y).val) →
      Serves (fun y => r (p y)) (fun y => u (p y)) (fun y => P (p y) (i y))
        (fun y => t (p y)) (fun _ b => [b])) :
    Serves r u (fun x => RecorderControllerPlan.capture (Q x) (c x) (j x) (L x) (P x))
      t (fun _ => opt encode) := by
  obtain ⟨flag,addr⟩ := RecorderControllerClock.capture f C W (c := c) normal input N J B
  refine dispatch _ _ flag addr (fun x => some (L x))
    (cat input (literal input [true]) E) ?_ ?_
  · intro x hx
    simp only [RecorderControllerPlan.capture,hx]
  · intro Y p i eq A
    have on : (fun y => RecorderControllerPlan.capture (Q (p y)) (c (p y)) (j (p y)) (L (p y)) (P (p y))) =
        (fun y => ResponseSamplerLocal.map (P (p y) (i y))
          (fun yes => if yes then some (L (p y)) else none)) := by
      funext y
      simp only [RecorderControllerPlan.capture,eq y]
    rw [on]
    apply transform _ (live p i eq A)
    intro Z s v q yes access V
    have old := access.get (E.restrict p)
    apply (byBit access.fit V (cat access.fit (literal access.fit [true]) old)
      (literal access.fit [false])).output
    intro z
    cases yes z <;> simp [opt]

theorem post (P : ∀ x, Fin ((S).copies.count (n x)) →
      Plan (Fin (Q x).W → Option (Bits (F.width (n x)))) (D x) (k x))
    (input : Fits r u) (N : Num r u n) (J : Num r u j) (B : Num r u (fun x => (c x).val))
    (E : Computes r u (fun x => encode (L x)))
    (live : ∀ {Y : Type} (p : Y → X) (i : ∀ y, Fin ((S).copies.count (n (p y)))),
      (∀ y, rootSite (I := I) (f := f) (c (p y)) (j (p y)) = some (i y)) →
      Num (fun y => r (p y)) (fun y => u (p y)) (fun y => (i y).val) →
      Serves (fun y => r (p y)) (fun y => u (p y)) (fun y => P (p y) (i y))
        (fun y => t (p y)) (fun _ z => List.ofFn (row z))) :
    Serves r u (fun x => RecorderControllerPlan.postSend (Q x) (c x) (j x) (L x) (P x))
      t (fun _ => opt encode) := by
  obtain ⟨flag,addr⟩ := RecorderControllerClock.post f C W (c := c) input N J B
  refine dispatch _ _ flag addr (fun x => some (L x))
    (cat input (literal input [true]) E) ?_ ?_
  · intro x hx
    simp only [RecorderControllerPlan.postSend,hx]
  · intro Y p i eq A
    have on : (fun y => RecorderControllerPlan.postSend (Q (p y)) (c (p y)) (j (p y)) (L (p y)) (P (p y))) =
        (fun y => ResponseSamplerLocal.map (P (p y) (i y))
          (fun z => some (Function.update (L (p y)) (i y) z))) := by
      funext y
      simp only [RecorderControllerPlan.postSend,eq y]
    rw [on]
    apply transform _ (live p i eq A)
    intro Z s v q z access V
    have old := access.get (E.restrict p)
    have count := access.get ((HonestImplementationPrograms.build f C W input N).count.restrict p)
    have val := access.get A
    have new := RecorderControllerCodec.update (t := fun a => L (p (q a))) (i := fun a => i (q a))
      (z := z) access.fit count old val V
    exact cat access.fit (literal access.fit [true]) new

end
end OwfCommit.RecorderControllerServe
