import V19ResponderProofCodec

/-! Classical input contract for the three stages of a sender tick. -/
namespace OwfCommit.V19ResponderProofClock

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (bytes)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19ResponderProofData V19ResponderProofCompose
open V19ResponderProofOption (encode)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofDriver
open ClassicalInteraction NativeSenderOpening
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19RoutineProofScan (wrap project)
open GraphWire (frame)
open V19ResponderProofCodec (Codec)
open V19ResponderProofOption (byCode failed present)
set_option maxRecDepth 2400


structure Clock {X : Type} (r : X → ℕ) (u : X → Word) {d k : X → ℕ}
    {C : X → Circuit} {M : X → Type} (P : ∀ x, Driver (C x) (M x) (d x) (k x))
    (a : ∀ x, Codec (C x) (M x)) (n : X → ℕ) : Prop where
  width : Computes r u (digits k)
  captureTime : Computes r u (digits fun x => (P x).captureTime)
  sendTime : Computes r u (digits fun x => (P x).sendTime)
  postTime : Computes r u (digits fun x => (P x).postTime)
  capture : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
    (j : Y → ℕ) (t : Y → Transcript) (c : ∀ y, (C (p y)).Control) (m : ∀ y, M (p y)),
    Access r u s v p → (∀ y, j y < n (p y)) → Computes s v (digits j) → History s v t →
    Computes s v (fun y => (a (p y)).control (c y)) →
    Computes s v (fun y => (a (p y)).memory (m y)) →
    Serves s v (fun y => (P (p y)).capture (j y) (t y) (c y) (m y))
      (fun y => (P (p y)).captureTime) (fun y => encode (a (p y)).memory)
  send : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
    (j : Y → ℕ) (t : Y → Transcript) (c : ∀ y, (C (p y)).Control),
    Access r u s v p → (∀ y, j y < n (p y)) → Computes s v (digits j) → History s v t →
    Computes s v (fun y => (a (p y)).control (c y)) →
    Serves s v (fun y => (P (p y)).send (j y) (t y) (c y))
      (fun y => (P (p y)).sendTime) (fun y => encode (a (p y)).sent)

  post : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
    (j : Y → ℕ) (t : Y → Transcript) (m : Y → Word) (c : ∀ y, (C (p y)).Control) (l : ∀ y, M (p y)),
    Access r u s v p → (∀ y, j y < n (p y)) → Computes s v (digits j) → History s v t →
    Computes s v m → Computes s v (fun y => (a (p y)).control (c y)) →
    Computes s v (fun y => (a (p y)).memory (l y)) →
    Serves s v (fun y => (P (p y)).post (j y) (t y) (m y) (c y) (l y))
      (fun y => (P (p y)).postTime) (fun y => encode (a (p y)).memory)

variable {X Y : Type} {r n d k : X → ℕ} {u : X → Word} {s : Y → ℕ} {v : Y → Word}
    {C : X → Circuit} {M : X → Type} {a : ∀ x, Codec (C x) (M x)}
    {P : ∀ x, Driver (C x) (M x) (d x) (k x)}

theorem Clock.pull (A : Clock r u P a n) {b : Y → X} (H : Access r u s v b) :
    Clock s v (fun y => P (b y)) (fun y => a (b y)) (fun y => n (b y)) where
  width := H.get A.width
  captureTime := H.get A.captureTime
  sendTime := H.get A.sendTime
  postTime := H.get A.postTime
  capture _ j t c m G := A.capture _ j t c m (H.trans G)
  send _ j t c G := A.send _ j t c (H.trans G)
  post _ j t m c l G := A.post _ j t m c l (H.trans G)

theorem Clock.block (A : Clock r u P a n) (h : Fits r u) :
    Computes r u (digits fun x => (P x).block) :=
  plus h (plus h A.captureTime A.sendTime) A.postTime

end
end OwfCommit.V19ResponderProofClock

