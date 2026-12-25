import V19RecordProofUniform
import V19RecordProofRoutines
import V19MotionProofAvailable
import V19TargetProofFreshCycle

/-! The uniform obligations for the recorder reduce to local operations
on the source and root. The root estimate label is supplied only to the
next repair, so its serialization can be chosen locally. -/
namespace OwfCommit.V19RecordProofGauges

open V19RecordProofSetup V19RecordProofNative V19RecordProofUniform
open V19TargetProofFreshCycle (Available)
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
  (c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1))
  (P : ∀ x, Pieces (G x) (b x) (D x) (k x) (g x) (w x) (l x) (z x))
  (ctrl : ∀ x, (G x).circuit.Control → Word)

local notation "S" => V19Grid.schedule I.wire f
local notation "Q" => (fun x => installed (G x) (b x))

structure Gauges (R : X → ℕ) (U : X → Word) (stop : X → ℕ) : Prop where
  capture : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (z : ∀ y, (G (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access R U s v p → (∀ y, j y < stop (p y)) → Num s v j → History s v t →
    Computes s v (fun y => ctrl (p y) (z y)) →
    (∀ y, sourceSite (I := I) (f := f) (normal := normal (p y)) (c (p y)) (j y) = some (i y)) →
    Num s v (fun y => (i y).val) →
    V19MotionProof.Available (fun y => (P (p y)).source (j y) (t y) (z y) (i y)) s v
  post : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (m : Y → Word) (z : ∀ y, (G (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access R U s v p → (∀ y, j y < stop (p y)) → Num s v j → History s v t →
    Computes s v m → Computes s v (fun y => ctrl (p y) (z y)) →
    (∀ y, rootSite (I := I) (f := f) (c (p y)) (j y) = some (i y)) →
    Num s v (fun y => (i y).val) →
    ∃ enc, Serves s v (fun y => ((P (p y)).estimate (j y) (t y) (m y) (z y) (i y)).plan)
      (fun y => l (p y)) enc ∧
        Available (fun y => (P (p y)).repair (j y) (t y) (m y) (z y) (i y)) s v enc

theorem pre (active : Gauges G c P ctrl r u N) :
    ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (j : Y → ℕ) (t : Y → Transcript) (z : ∀ y, (G (p y)).circuit.Control)
      (i : ∀ y, Fin ((S).copies.count (n (p y)))),
    Access r u s v p → (∀ y, j y < N (p y)) → Num s v j → History s v t →
    Computes s v (fun y => ctrl (p y) (z y)) →
    (∀ y, sourceSite (I := I) (f := f) (normal := normal (p y)) (c (p y)) (j y) = some (i y)) →
    Num s v (fun y => (i y).val) →
    Serves s v (fun y => ((P (p y)).source (j y) (t y) (z y) (i y)).script.plan)
      (fun y => g (p y)) (fun _ flag => [flag]) := by
  intro Y s v p j t z i A early J T Z eq I'
  have clock : (fun y => ((P (p y)).source (j y) (t y) (z y) (i y)).script.time) =
      (fun y => g (p y)) := funext fun y => (P (p y)).duration _ _ _ _
  rw [← clock]
  exact (active.capture p j t z i A early J T Z eq I').serves

end
end OwfCommit.V19RecordProofGauges
