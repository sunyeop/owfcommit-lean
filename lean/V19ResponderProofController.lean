import V19ResponderProofDispatch
import V19ResponderProofRange
import V19ResponderProofStep

/-! Uniform replay through the recorded prefix and the unrecorded tail. -/
namespace OwfCommit.V19ResponderProofController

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


structure Controller {X : Type} (r : X → ℕ) (u : X → Word)
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (n slots : X → ℕ) {p k : X → ℕ} {D : X → Circuit} (g : ∀ x, (D x).Control → Word)
    (P : ∀ x, Driver (D x) (lists I f (n x) (slots x)) (p x) (k x)) : Prop where
  fit : Fits r u
  size : Computes r u (digits n)
  slotsCode : Computes r u (digits slots)
  clock : Clock r u P (fun x => codec I f (n x) (slots x) (D x) (g x))
    (fun x => total (V19Grid.schedule I.wire f) (n x) (V19Abort.rule I.wire f))
  start : Computes r u (fun x => g x (D x).control)
  limits : ∃ b : X → ℕ, Poly r b ∧ ∀ x,
    Limits (P x) (codec I f (n x) (slots x) (D x) (g x)) (V19Abort.rule I.wire f) (n x) (b x)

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

include H

theorem Controller.pull {Y : Type} {s : Y → ℕ} {v : Y → Word} {a : Y → X} (B : Access r u s v a) :
    Controller s v I f (fun i => n (a i)) (fun i => slots (a i))
      (fun i => g (a i)) (fun i => P (a i)) where
  fit := B.fit
  size := B.get H.size
  slotsCode := B.get H.slotsCode
  clock := H.clock.pull B
  start := B.get H.start
  limits := by
    obtain ⟨l,L,F⟩ := H.limits
    exact ⟨fun i => l (a i),L.compose (a := a) B.scale,fun i => F (a i)⟩

theorem seed (M : Computes r u (fun x => V19RecordProofCodec.encode (m x))) :
    Computes r u (fun x => encode ((A) x).state (some (initial (D x) (m x)))) := by
  let y := fun x => initial (D x) (m x)
  have T := literal H.fit (record [])
  exact present (f := y) (e := fun x => ((A) x).state) H.fit
    (V19ResponderProofCodec.store (a := A) (y := y) H.fit T H.start M)

variable (hf : Secure f) (C : Code I) (W : WidthCode d)
    (Z : Computes r u (fun x => List.ofFn (z x)))
include hf C W Z

theorem prior (J : Computes r u (digits j))
    (L : ∀ x, j x ≤ total S (n x) R)
    (B : Computes r u (digits fun x => (c x).val))
    (M : Computes r u (fun x => V19RecordProofCodec.encode (m x))) :
    Serves r u (fun x => earlierSteps (P x) S (n x) R (V19ScheduledRecorder.choose I f (n x))
      (componentActive S (n x) (c x)) (z x) (m x) (j x))
      (fun x => j x*(P x).block) (fun x => encode ((A) x).state) := by
  simp only [V19ResponderProofRange.front]
  apply V19ResponderProofLoop.serves
  refine ⟨J,H.clock.width,H.clock.block H.fit,seed (m := m) H M,?_,?_⟩
  · obtain ⟨b,poly,F⟩ := H.limits
    refine ⟨_,V19ResponderProofSpace.poly poly (size H.fit J),?_⟩
    intro x l h lt _
    exact frontRoom (F x) _ h lt.le
  · intro Y s v a l q G small index E
    have enough := fun y => (small y).trans_le (L (a y))
    apply V19ResponderProofStep.recorded (o := q) (H.clock.pull G) G.fit enough index E
      (fun y => ((A) (a y)).state)
      (fun y => step (P (a y)) S (n (a y)) R (V19ScheduledRecorder.choose I f (n (a y)))
        (componentActive S (n (a y)) (c (a y))) (z (a y)) (l y))
      (fun y => earlier (C := D (a y)) S (n (a y)) R (V19ScheduledRecorder.choose I f (n (a y)))
        (componentActive S (n (a y)) (c (a y))) (z (a y)) (l y))
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    intro U w v' b t e K T V
    let M := G.trans K
    exact V19ResponderProofDispatch.earlierCode (D := fun i => D (a (b i)))
      (g := fun i => g (a (b i))) (e := e) (z := fun i => z (a (b i)))
      (c := fun i => c (a (b i))) hf C W K.fit (M.get H.size) T (M.get Z) V
      (M.get H.slotsCode) (M.get B) (K.get index)

theorem suffix (l : X → ℕ) (L : Computes r u (digits l)) (J : Computes r u (digits j))
    (len : ∀ x, l x+j x ≤ total S (n x) R)
    (O : Computes r u (fun x => encode ((A) x).state (o x))) :
    Serves r u (fun x => V19ResponderProofSequence.tail (P x) S (n x) R
      (z x) (o x) (l x) (j x)) (fun x => j x*(P x).sendTime)
      (fun x => encode ((A) x).state) := by
  simp only [V19ResponderProofRange.back]
  apply V19ResponderProofLoop.serves
  refine ⟨J,H.clock.width,H.clock.sendTime,O,?_,?_⟩
  · obtain ⟨b,poly,F⟩ := H.limits
    have len := fits_of_computes O H.fit
    refine ⟨_,len.add (V19ResponderProofSpace.poly poly (len.add (size H.fit J))),?_⟩
    intro x i h lt _
    exact backRoom (F x) _ h lt.le
  · intro Y s v a i q G small index E
    have enough (y) : l (a y) + i y < total S (n (a y)) R :=
      (Nat.add_lt_add_left (small y) _).trans_le (len (a y))
    have tick := plus G.fit (G.get L) index
    apply V19ResponderProofStep.plain (o := q) (H.clock.pull G) G.fit enough tick E
      (fun y => V19ResponderProofRoute.reply (C := D (a y)) S (n (a y)) R (z (a y)))
      (fun y => native (P (a y)) S (n (a y)) R (z (a y)) (l (a y)+i y))
      (fun _ => rfl) (fun _ _ => rfl)
    intro U w v' b t e K T V
    let M := G.trans K
    exact V19ResponderProofDispatch.plain (D := fun y => D (a (b y)))
      (g := fun y => g (a (b y))) (e := e) (z := fun y => z (a (b y))) hf C W
      K.fit (M.get H.size) T (M.get Z) V


end
end OwfCommit.V19ResponderProofController

