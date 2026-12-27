import OwfCommit.Recording.Controller.Cells

/-! The public cap is compiled once. Every active operation receives
a short transcript, mask and sender control even on arbitrary caller
inputs. -/
namespace OwfCommit.RecorderControllerGuard

open WordAlgorithmTrace (record)
open RecorderControllerLocal (Uniform)
open RecorderControllerSetup RecorderControllerNative RecorderControllerGauges
open WordAlgorithmJoin (digits)
open WordAlgorithmSum (logTwo)
open RepairOperation (label route)
open RecorderControllerCodec (cell)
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
  {X : Type} {r n a b D k N z g l w : X → ℕ} {u : X → Word}
  {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool}
  (G : ∀ x, RootScheduledSetup.Parameters I f (n x) (normal x) (sign x) (a x))
  (ctrl : ∀ x, (G x).circuit.Control → Word)
  (L : X → ℕ)
  (B : ∀ x, Cells (G x) (b x) (ctrl x) (L x) (D x) (k x) (l x) (z x))
local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => (fun x => installed (G x) (b x))
local notation "E₀" => (fun x => RootTerminalEstimate.Label ((G x).precision (b x)))
local notation "seeds" => (fun x => TreeSourceExtraction.fingerprintBits (d (n x)) (b x))

structure ShortUniform (r : X → ℕ) (u : X → Word) : Prop where
  cap : Num r u L
  initial : Computes r u (fun x => ctrl x (G x).circuit.control)
  memory : Num r u D
  width : Num r u k
  stops : Num r u (fun x => (Q x).T)
  padded : Num r u (fun x => (Q x).padded)
  bits : Num r u seeds
  estimateTime : Num r u l
  operationTime : Num r u z
  capture : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (t : ∀ y, Short record (L (p y))) (w : ∀ y, Short (ctrl (p y)) (L (p y)))
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access r u s v p → History s v (fun y => (t y).val) →
    Computes s v (fun y => ctrl (p y) (w y).val) →
    Num s v (fun y => (i y).val) →
    Serves s v (fun y => ((B (p y)).estimate (t y) (w y) (i y)).plan)
      (fun y => l (p y)) (fun _ => label)
  operation : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (t : ∀ y, Short record (L (p y))) (w : ∀ y, Short (ctrl (p y)) (L (p y)))
      (i : ∀ y, Fin ((S).copies.count (n (p y))))
      (e : ∀ y, Fin (Q (p y)).estimates) (c : ∀ y, Fin (Q (p y)).padded)
      (g : ∀ y, Fin (2^seeds (p y))),
    Access r u s v p → History s v (fun y => (t y).val) →
    Computes s v (fun y => ctrl (p y) (w y).val) →
    Num s v (fun y => (i y).val) →
    Num s v (fun y => (e y).val) → Num s v (fun y => (c y).val) →
    Computes s v (fun y => List.ofFn ((route (w := seeds (p y)) rfl).symm (g y))) →
    Serves s v (fun y => ((B (p y)).operation (t y) (w y) (i y) (e y) (c y) (g y)).plan)
      (fun y => z (p y)) (fun _ flag => [flag])
  root : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (t : ∀ y, Short record (L (p y))) (m : ∀ y, Short id (L (p y))) (w : ∀ y, Short (ctrl (p y)) (L (p y)))
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access r u s v p → History s v (fun y => (t y).val) →
    Computes s v (fun y => (m y).val) → Computes s v (fun y => ctrl (p y) (w y).val) →
    Num s v (fun y => (i y).val) →
    Serves s v (fun y => ((B (p y)).root (t y) (m y) (w y) (i y)).plan)
      (fun y => l (p y)) (fun _ => label)
  repair : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (t : ∀ y, Short record (L (p y))) (m : ∀ y, Short id (L (p y))) (w : ∀ y, Short (ctrl (p y)) (L (p y)))
      (i : ∀ y, Fin ((S).copies.count (n (p y)))) (e : ∀ y, E₀ (p y)),
    Access r u s v p → History s v (fun y => (t y).val) →
    Computes s v (fun y => (m y).val) → Computes s v (fun y => ctrl (p y) (w y).val) →
    Num s v (fun y => (i y).val) →
    Computes s v (fun y => label (e y)) →
    Serves s v (fun y => ((B (p y)).repair (t y) (m y) (w y) (i y) (e y)).plan)
      (fun y => z (p y)) (fun _ t => List.ofFn (cell t))

variable (small : ∀ x, (ctrl x (G x).circuit.control).length ≤ 1)
    (H : ShortUniform G ctrl L B r u)

include H in
theorem unrestricted :
    Uniform G (fun x => run (G x) (b x) (ctrl x) (L x) (small x) (B x)) ctrl r u where
  memory := H.memory
  width := H.width
  stops := H.stops
  padded := H.padded
  bits := H.bits
  estimateTime := H.estimateTime
  operationTime := H.operationTime
  capture p _ t w i A _ T U I' :=
    H.capture p (fun y => trace (L (p y)) (t y))
      (fun y => limit (ctrl (p y)) (G (p y)).circuit.control (small (p y)) (L (p y)) (w y)) i A
      (compute (fun _ => record) (fun _ => []) (fun _ => by decide) t A.fit (A.get H.cap)
        (WordAlgorithmHistory.empty A.fit) T)
      (compute (fun y => ctrl (p y)) (fun y => (G (p y)).circuit.control) (fun y => small (p y))
        w A.fit (A.get H.cap) (A.get H.initial) U) I'
  operation p _ t w i e c g A _ T U I' :=
    H.operation p (fun y => trace (L (p y)) (t y))
      (fun y => limit (ctrl (p y)) (G (p y)).circuit.control (small (p y)) (L (p y)) (w y)) i e c g A
      (compute (fun _ => record) (fun _ => []) (fun _ => by decide) t A.fit (A.get H.cap)
        (WordAlgorithmHistory.empty A.fit) T)
      (compute (fun y => ctrl (p y)) (fun y => (G (p y)).circuit.control) (fun y => small (p y))
        w A.fit (A.get H.cap) (A.get H.initial) U) I'
  root p _ t m w i A _ T M U I' :=
    H.root p (fun y => trace (L (p y)) (t y)) (fun y => message (L (p y)) (m y))
      (fun y => limit (ctrl (p y)) (G (p y)).circuit.control (small (p y)) (L (p y)) (w y)) i A
      (compute (fun _ => record) (fun _ => []) (fun _ => by decide) t A.fit (A.get H.cap)
        (WordAlgorithmHistory.empty A.fit) T)
      (compute (fun _ => (id : Word → Word)) (fun _ => []) (fun _ => by decide) m A.fit
        (A.get H.cap) (WordAlgorithmRelease.literal A.fit []) M)
      (compute (fun y => ctrl (p y)) (fun y => (G (p y)).circuit.control) (fun y => small (p y))
        w A.fit (A.get H.cap) (A.get H.initial) U) I'
  repair p _ t m w i e A _ T M U I' :=
    H.repair p (fun y => trace (L (p y)) (t y)) (fun y => message (L (p y)) (m y))
      (fun y => limit (ctrl (p y)) (G (p y)).circuit.control (small (p y)) (L (p y)) (w y)) i e A
      (compute (fun _ => record) (fun _ => []) (fun _ => by decide) t A.fit (A.get H.cap)
        (WordAlgorithmHistory.empty A.fit) T)
      (compute (fun _ => (id : Word → Word)) (fun _ => []) (fun _ => by decide) m A.fit
        (A.get H.cap) (WordAlgorithmRelease.literal A.fit []) M)
      (compute (fun y => ctrl (p y)) (fun y => (G (p y)).circuit.control) (fun y => small (p y))
        w A.fit (A.get H.cap) (A.get H.initial) U) I'

end
end OwfCommit.RecorderControllerGuard
