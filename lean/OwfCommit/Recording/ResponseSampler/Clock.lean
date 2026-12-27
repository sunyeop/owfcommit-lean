import OwfCommit.Recording.ResponseSampler.Codec

/-! Classical input contract for the three stages of a sender tick. -/
namespace OwfCommit.ResponseSamplerClock

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (bytes)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerData ResponseSamplerCompose
open ResponseSamplerOption (encode)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerDriver
open ClassicalInteraction NativeSenderOpening
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open WordAlgorithmScan (wrap project)
open GraphWire (frame)
open ResponseSamplerCodec (Codec)
open ResponseSamplerOption (byCode failed present)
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
end OwfCommit.ResponseSamplerClock
