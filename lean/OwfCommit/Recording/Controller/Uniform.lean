import OwfCommit.Recording.Controller.Serve
import OwfCommit.Recording.Controller.Driver
import OwfCommit.Recording.ResponseSampler.Clock

/-! A single uniform controller dispatches both recording clocks, even when
the selected classical component depends on the controller input. -/
namespace OwfCommit.RecorderControllerUniform

open ClassicalInteraction StackProgramCode WordAlgorithmCalc
open RecorderControllerErase RecorderControllerDriver ResponseSamplerData
open ResponseSamplerCodec (Codec)
open ResponseSamplerClock (Clock)
open WordAlgorithmHistory (History)
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
open TargetReductionMatrix (Num)
open RecorderControllerCodec (encode row)
open MeasuredProgramPlan (Plan)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {X : Type} {r n D k N : X → ℕ} {u : X → Word}
  {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool} (Q : ∀ x, PublicModel.Recorder I f (n x) (normal x) (sign x))
  (c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1))
  (P : ∀ x, Stages (Q x) (D x) (k x))
  (ctrl : ∀ x, (Q x).circuit.Control → Word)

local notation "S" => ProtocolGrid.schedule I.wire f

def codec (x : X) : Codec (Q x).circuit (Lists (Q x)) := ⟨ctrl x,encode⟩

structure Reads (R : X → ℕ) (U : X → Word) (stop : X → ℕ) : Prop where
  capture : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (z : ∀ y, (Q (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access R U s v p → (∀ y, j y < stop (p y)) → Num s v j → History s v t →
    Computes s v (fun y => ctrl (p y) (z y)) →
    (∀ y, sourceSite (I := I) (f := f) (normal := normal (p y)) (c (p y)) (j y) = some (i y)) →
    Num s v (fun y => (i y).val) →
    Serves s v (fun y => (P (p y)).pre (j y) (t y) (z y) (i y))
      (fun y => (P (p y)).captureTime) (fun _ flag => [flag])
  post : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (m : Y → Word) (z : ∀ y, (Q (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access R U s v p → (∀ y, j y < stop (p y)) → Num s v j → History s v t →
    Computes s v m → Computes s v (fun y => ctrl (p y) (z y)) →
    (∀ y, rootSite (I := I) (f := f) (c (p y)) (j y) = some (i y)) →
    Num s v (fun y => (i y).val) →
    Serves s v (fun y => (P (p y)).after (j y) (t y) (m y) (z y) (i y))
      (fun y => (P (p y)).postTime) (fun _ z => List.ofFn (row z))

theorem clock (C : Code I) (W : WidthCode d)
    (A : Num r u n) (B : Num r u (fun x => (c x).val)) (K : Num r u k)
    (preTime : Num r u (fun x => (P x).captureTime))
    (ordinaryTime : Num r u (fun x => (P x).sendTime))
    (postTime : Num r u (fun x => (P x).postTime))
    (live : Reads Q c P ctrl r u N)
    (send : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (z : ∀ y, (Q (p y)).circuit.Control),
      Access r u s v p → (∀ y, j y < N (p y)) → Num s v j → History s v t →
      Computes s v (fun y => ctrl (p y) (z y)) →
      Serves s v (fun y => (P (p y)).send (j y) (t y) (z y))
        (fun y => (P (p y)).sendTime)
        (fun y => ResponseSamplerOption.encode (codec Q ctrl (p y)).sent)) :
    Clock r u (fun x => driver (Q x) (c x) (P x)) (codec Q ctrl) N where
  width := K
  captureTime := preTime
  sendTime := ordinaryTime
  postTime := postTime
  capture p j t z L access early J T Z E :=
    RecorderControllerServe.capture (fun y => Q (p y)) (fun y => c (p y)) L C W
      (fun y => (P (p y)).pre (j y) (t y) (z y)) access.fit (access.get A) J (access.get B) E
      fun q i eq I' => live.capture (fun y => p (q y)) (fun y => j (q y)) (fun y => t (q y))
        (fun y => z (q y)) i (access.restrict q) (fun y => early (q y))
        (J.restrict q) (T.restrict q) (Z.restrict q) eq I'
  send := send
  post p j t m z L access early J T M Z E :=
    RecorderControllerServe.post (fun y => Q (p y)) (fun y => c (p y)) L C W
      (fun y => (P (p y)).after (j y) (t y) (m y) (z y)) access.fit (access.get A) J (access.get B) E
      fun q i eq I' => live.post (fun y => p (q y)) (fun y => j (q y)) (fun y => t (q y))
        (fun y => m (q y)) (fun y => z (q y)) i (access.restrict q) (fun y => early (q y))
        (J.restrict q) (T.restrict q) (M.restrict q) (Z.restrict q) eq I'

end
end OwfCommit.RecorderControllerUniform
