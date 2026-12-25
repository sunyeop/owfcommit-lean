import V19ResponderProofController
import V19TargetProofTimes

/-! The transition at the selected copy uses the saved packet and the supplied challenge. -/
namespace OwfCommit.V19ResponderProofCut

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
open V19PrivateStopping (Active componentActive wire)
open V19BranchExecution (answerAt)
open V19KeyInjection (Tape)
open V19ResponderProofRoute (reply earlier arriving)
open V19ScheduledRecorder (choose)
open V19RecordProofCodec (Table)
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19FairTapeMachine (WidthCode)
open V19PooledInverterInstrument (Component)
open V19IndexedWireHash (Code)
set_option maxHeartbeats 1400000
attribute [local irreducible] V19Grid.schedule V19Abort.rule

open V19ResponderProofDispatch (codec lists)
open V19ResponderProofClock (Clock)
open V19ResponderProofSpace (Limits)
open V19ResponderProofPost (offset total later)
open V19ResponderProofRound (step mask arrive native)
open V19ResponderProofSequence (earlierSteps initial beginAt)
open V19ResponderProofLoop (Iterate)
open V19ResponderProofRange (frontRoom backRoom)
open V19PreKeyExecution (boundary)
open V19KeyInjection (inject Rest)
open V19ResponderProofController (Controller seed prior suffix)
open V19ResponderProofPost (post postTime)
variable {X : Type} {r n slots p k j : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {D : X → Circuit} {g : ∀ x, (D x).Control → Word}
    {P : ∀ x, Driver (D x) (lists I f (n x) (slots x)) (p x) (k x)}
    (H : Controller r u I f n slots g P)
    {z : ∀ x, Tape (V19Grid.schedule I.wire f) (n x)}
    {c : ∀ x, Component I f (n x)}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {m : ∀ x, lists I f (n x) (slots x)}
    {o : ∀ x, Option (Record (D x) (lists I f (n x) (slots x)))}
    {rest : ∀ x, Rest (V19Grid.schedule I.wire f) (n x) (i x)}

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f
local notation "A" => fun x => codec I f (n x) (slots x) (D x) (g x)

variable (hf : Secure f) (C : Code I) (W : WidthCode d)
    (B : Computes r u (digits fun x => (c x).val))
    (J : Computes r u (digits fun x => (i x).val))
    (L : ∀ x, offset (V19Grid.schedule I.wire f) (n x) (i x) ≤
      total (V19Grid.schedule I.wire f) (n x) (V19Abort.rule I.wire f))

include hf C W H B J L


theorem arrival (Z : Computes r u (fun x => List.ofFn (z x)))
    (O : Computes r u (fun x => encode ((A) x).state (o x))) :
    Serves r u (fun x => arrive (P x) S (n x) R (V19ScheduledRecorder.choose I f (n x))
      (componentActive S (n x) (c x)) (z x) (i x) (o x))
      (fun x => (P x).block) (fun x => encode ((A) x).state) := by
  have pos (x) : answerAt S (n x) (i x) < total S (n x) R := L x
  have tick := plus H.fit
    (V19TargetProofTimes.before f C W (i := i) H.fit H.size J) (number H.fit 1)
  apply V19ResponderProofStep.recorded (o := o) H.clock H.fit pos tick O
    (fun x => ((A) x).state)
    (fun x => arrive (P x) S (n x) R (V19ScheduledRecorder.choose I f (n x))
      (componentActive S (n x) (c x)) (z x) (i x))
    (fun x => arriving (C := D x) S (n x) R (V19ScheduledRecorder.choose I f (n x))
      (componentActive S (n x) (c x)) (z x) (i x))
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  intro Y s v p t e G T E
  exact V19ResponderProofDispatch.arrivalCode (D := fun y => D (p y)) (g := fun y => g (p y))
    (e := e) (z := fun y => z (p y)) (c := fun y => c (p y)) (i := fun y => i (p y))
    hf C W G.fit (G.get H.size) T (G.get Z) E (G.get H.slotsCode) (G.get B) (G.get J)

theorem prepare
    (Z : Computes r u (fun x => List.ofFn (inject S (n x) (i x) (fun _ => false) (rest x))))
    (M : Computes r u (fun x => V19RecordProofCodec.encode (m x))) :
    Serves r u (fun x => beginAt (P x) S (n x) R (V19ScheduledRecorder.choose I f (n x))
      (componentActive S (n x) (c x)) (i x) (rest x) (m x))
      (fun x => (boundary S (n x) (i x)+1)*(P x).block)
      (fun x => encode ((A) x).saved) := by
  have first (x) : boundary S (n x) (i x) < total S (n x) R := (Nat.le_succ _).trans_lt (L x)
  have clock := V19TargetProofTimes.before f C W (i := i) H.fit H.size J
  have start := prior (c := c) (m := m) H hf C W Z clock (fun x => (first x).le) B M
  simp only [beginAt,Nat.succ_mul]
  apply thenDo (fun x => mask (P x) (boundary S (n x) (i x))) start H.clock.width
    (times H.fit clock (H.clock.block H.fit))
  intro Y s v p h G _ _ E
  exact V19ResponderProofStep.save (H.clock.pull G) G.fit (fun y => first (p y))
    (G.get clock) E

theorem resume {key : ∀ x, Bits ((S).setup (n x)).keyWidth}
    {y : ∀ x, Saved (D x) (lists I f (n x) (slots x))}
    (Z : Computes r u (fun x => List.ofFn (inject S (n x) (i x) (key x) (rest x))))
    (Y : Computes r u (fun x => ((A) x).saved (y x))) :
    Serves r u (fun x => post (P x) S (n x) R (V19ScheduledRecorder.choose I f (n x))
      (componentActive S (n x) (c x)) (i x) (key x) (rest x) (y x))
      (fun x => postTime (P x) S (n x) R (i x)) (fun x => encode ((A) x).state) := by
  let z := fun x => inject S (n x) (i x) (key x) (rest x)
  obtain ⟨T,E⟩ := V19ResponderProofCodec.saved (a := A) (z := y) H.fit Y
  have stored := V19ResponderProofDispatch.plain (D := D) (g := g) (e := fun x => (y x).2)
    (z := z) hf C W H.fit H.size T Z E

  let q := fun x => V19ResponderProofRoute.reply (C := D x) S (n x) R (z x) (y x).1 (y x).2
  have sent := arrival (c := c) (i := i) (o := q) (z := z) H hf C W B J L Z stored
  have start := V19TargetProofTimes.after f C W (i := i) H.fit H.size J
  have count := V19TargetProofTimes.rest f C W (i := i) H.fit H.size J
  have le (x) : offset S (n x) (i x) + later S (n x) R (i x) ≤ total S (n x) R :=
    (Nat.add_sub_of_le (L x)).le
  simp only [post,postTime]
  apply thenDo (fun x v => V19ResponderProofSequence.tail (P x) S (n x) R (z x) v
    (offset S (n x) (i x)) (later S (n x) R (i x))) sent H.clock.width (H.clock.block H.fit)
  intro Y s v p h G _ _ E
  exact suffix (z := fun y => z (p y)) (H.pull G) hf C W (G.get Z)
    (fun y => offset S (n (p y)) (i (p y))) (G.get start) (G.get count)
    (fun y => le (p y)) E


end
end OwfCommit.V19ResponderProofCut

