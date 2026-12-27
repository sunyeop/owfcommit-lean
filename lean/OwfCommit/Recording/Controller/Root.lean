import OwfCommit.Recording.Controller.Cells
import OwfCommit.Recording.TrialSubspace.Slot

/-! Stopped-root service at every short packet on the padded guard. -/
namespace OwfCommit.RecorderControllerRoot

open WordAlgorithmTrace (record)
open TrialSubspace (Run duration)
open RepairOperation (Exact)
open RootCircuitRead (RecordMatch)
open CommonPhysicalRoot (select)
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
local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => (fun x => installed (G x) (b x))
local notation "E₀" => (fun x => RootTerminalEstimate.Label ((G x).precision (b x)))
local notation "seeds" => (fun x => TreeSourceExtraction.fingerprintBits (d (n x)) (b x))


abbrev eta (x : X) (q : ℕ) := PublicRepairSchedule.η ((G x).precision q) / 2

structure Family (e : ∀ x, Fin (G x).circuit.memory ↪ Fin (2^D x)) (r : X → ℕ) (u : X → Word)
    (b k l : X → ℕ) where
  estimate : ∀ x, Transcript → Message → (G x).circuit.Control →
    Fin ((S).copies.count (n x)) →
    Run (RootTerminalEstimate.Label ((G x).precision (b x))) (2^D x) (k x) (l x)
  repair : ∀ x, Transcript → Message → (G x).circuit.Control →
    Fin ((S).copies.count (n x)) → RootTerminalEstimate.Label ((G x).precision (b x)) →
    Run (Option (Bits (F.width (n x)))) (2^D x) (k x) (duration ((G x).precision (b x)))
  correct : ∀ x t (m : Message) c i,
    (record t).length + m.length + (ctrl x c).length ≤ L x →
    (select I f (G x).circuit (n x) i t m c).isSome = true →
    Exact (e x) (estimate x t m c i).plan (l x)
      ((G x).estimate (b x) (select I f (G x).circuit (n x) i t m c) ())
  match_repair : ∀ x t (m : Message) c i,
    (record t).length + m.length + (ctrl x c).length ≤ L x →
    (select I f (G x).circuit (n x) i t m c).isSome = true →
    ∀ y, RecordMatch ((G x).trial (select I f (G x).circuit (n x) i t m c))
      ((G x).estimate (b x) (select I f (G x).circuit (n x) i t m c))
      ((G x).raw (b x)) (eta G x (b x)) ((G x).precision (b x))
      y (e x) (repair x t m c i y)
  serves : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (t : Y → Transcript) (m : Y → Word) (w : ∀ y, (G (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access r u s v p → History s v t →
    Computes s v m → Computes s v (fun y => ctrl (p y) (w y)) →
    Num s v (fun y => (i y).val) →
    Serves s v (fun y => (estimate (p y) (t y) (m y) (w y) (i y)).plan)
      (fun y => l (p y)) (fun _ => label)
  repairs : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (t : Y → Transcript) (m : Y → Word) (w : ∀ y, (G (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))) (e : ∀ y, RootTerminalEstimate.Label ((G (p y)).precision (b (p y)))),
    Access r u s v p → History s v t →
    Computes s v m → Computes s v (fun y => ctrl (p y) (w y)) →
    Num s v (fun y => (i y).val) →
    Computes s v (fun y => label (e y)) →
    Serves s v (fun y => (repair (p y) (t y) (m y) (w y) (i y) (e y)).plan)
      (fun y => duration ((G (p y)).precision (b (p y)))) (fun _ t => List.ofFn (cell t))

end
end OwfCommit.RecorderControllerRoot
