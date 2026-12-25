import V19RecordProofGauges
import V19RecordProofLocal

/-! Uniform access to the four single-site routines is enough to run
either recorder stage over arbitrary rebased controller inputs. -/
namespace OwfCommit.V19RecordProofLocal

open V19RecordProofSetup V19RecordProofNative V19RecordProofGauges
open V19RoutineProofJoin (digits)
open V19RoutineProofSum (logTwo)
open V19MotionProof (label route)
open V19RecordProofCodec (cell)
open ClassicalInteraction V19StackProofCode V19RoutineProofCalc
open V19RecordProofErase V19RecordProofDriver V19ResponderProofData
open V19ResponderProofCodec (Codec)
open V19ResponderProofClock (Clock)
open V19RoutineProofHistory (History)
open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
open V19TargetProofMatrix (Num)
open V19RecordProofCodec (encode row)
open V19FlowProofPlan (Plan)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {X : Type} {r n a b D k N z g l w : X → ℕ} {u : X → Word}
  {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool}
  (G : ∀ x, V19RootScheduledSetup.Parameters I f (n x) (normal x) (sign x) (a x))
  (B : ∀ x, Measurements (G x) (b x) (D x) (k x) (l x) (z x))
  (ctrl : ∀ x, (G x).circuit.Control → Word)

local notation "S" => V19Grid.schedule I.wire f
local notation "Q" => (fun x => installed (G x) (b x))
local notation "E₀" => (fun x => V19RootTerminalEstimate.Label ((G x).precision (b x)))
local notation "seeds" => (fun x => V19SourceExtraction.fingerprintBits (d (n x)) (b x))

structure Uniform (r : X → ℕ) (u : X → Word) : Prop where
  memory : Num r u D
  width : Num r u k
  stops : Num r u (fun x => (Q x).T)
  padded : Num r u (fun x => (Q x).padded)
  bits : Num r u seeds
  estimateTime : Num r u l
  operationTime : Num r u z
  capture : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (w : ∀ y, (G (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access r u s v p → Num s v j → History s v t →
    Computes s v (fun y => ctrl (p y) (w y)) →
    Num s v (fun y => (i y).val) →
    Serves s v (fun y => ((B (p y)).estimate (j y) (t y) (w y) (i y)).plan)
      (fun y => l (p y)) (fun _ => label)
  operation : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (w : ∀ y, (G (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y))))
      (e : ∀ y, Fin (Q (p y)).estimates) (c : ∀ y, Fin (Q (p y)).padded)
      (g : ∀ y, Fin (2^seeds (p y))),
    Access r u s v p → Num s v j → History s v t →
    Computes s v (fun y => ctrl (p y) (w y)) →
    Num s v (fun y => (i y).val) →
    Num s v (fun y => (e y).val) → Num s v (fun y => (c y).val) →
    Computes s v (fun y => List.ofFn ((route (w := seeds (p y)) rfl).symm (g y))) →
    Serves s v (fun y => ((B (p y)).operation (j y) (t y) (w y) (i y) (e y) (c y) (g y)).plan)
      (fun y => z (p y)) (fun _ flag => [flag])
  root : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (m : Y → Word) (w : ∀ y, (G (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access r u s v p → Num s v j → History s v t →
    Computes s v m → Computes s v (fun y => ctrl (p y) (w y)) →
    Num s v (fun y => (i y).val) →
    Serves s v (fun y => ((B (p y)).root (j y) (t y) (m y) (w y) (i y)).plan)
      (fun y => l (p y)) (fun _ => label)
  repair : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (m : Y → Word) (w : ∀ y, (G (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))) (e : ∀ y, E₀ (p y)),
    Access r u s v p → Num s v j → History s v t →
    Computes s v m → Computes s v (fun y => ctrl (p y) (w y)) →
    Num s v (fun y => (i y).val) →
    Computes s v (fun y => label (e y)) →
    Serves s v (fun y => ((B (p y)).repair (j y) (t y) (m y) (w y) (i y) (e y)).plan)
      (fun y => z (p y)) (fun _ t => List.ofFn (cell t))

end
end OwfCommit.V19RecordProofLocal
