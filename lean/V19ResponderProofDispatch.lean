import V19ResponderProofCodec
import V19TargetProofDispatch
import V19ResponderProofEngine

/-! Successful dispatch appends one validated public exchange and preserves both private classical fields. -/
namespace OwfCommit.V19ResponderProofDispatch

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

variable {X : Type} {r n slots j : X → ℕ} {u : X → Word} {t : X → Transcript}
  {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : Secure f) (C : Code I) (W : WidthCode d)

abbrev lists (I : Index F) (f : FunctionFamily d) (m s : ℕ) :=
  Table ((V19Grid.schedule I.wire f).copies.count m) s (F.width m)

def codec (I : Index F) (f : FunctionFamily d) (m s : ℕ) (D : Circuit)
    (g : D.Control → Word) : Codec D (lists I f m s) :=
  ⟨g,V19RecordProofCodec.encode⟩

variable {D : X → Circuit} {g : ∀ x, (D x).Control → Word}
    {e : ∀ x, Emitted (D x) (lists I f (n x) (slots x))}
    {z : ∀ x, Tape (V19Grid.schedule I.wire f) (n x)}
    {c : ∀ x, Component I f (n x)}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f
local notation "A" => fun x => codec I f (n x) (slots x) (D x) (g x)


variable (h : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x)))
    (E : Computes r u (fun x => (codec I f (n x) (slots x) (D x) (g x)).out (e x)))

include hf C W h N T Z E

theorem routed {q : ∀ x, Option (Record (D x) (lists I f (n x) (slots x)))}
    (flag : Computes r u (fun x => [(q x).isSome]))
    (value : ∀ x y, q x = some y →
      y = (t x ++ [((e x).1,wire S (n x) R (z x) (t x) (e x).1)],(e x).2)) :
    Computes r u (fun x => encode ((A) x).state (q x)) := by
  obtain ⟨B,G,L⟩ := V19ResponderProofCodec.unpack (a := A) (e := e) h E
  have Y := V19TargetProofReply.extended hf C W (z := z) h N T Z B
  let q₀ := fun x => (t x ++ [((e x).1,wire S (n x) R (z x) (t x) (e x).1)],(e x).2)
  have stored := V19ResponderProofCodec.store (a := A) (y := q₀) h Y G L
  have valid := present (f := q₀) (e := fun x => ((A) x).state) h stored
  apply V19ResponderProofOption.byFlag (o := q) h flag
  · intro Y p y eq
    apply (valid.restrict p).output
    intro i
    simp only [eq,value _ _ (eq i),q₀]
  · intro Y p eq
    apply (literal (h.restrict p) [false]).output
    intro i
    simp only [eq,encode]

theorem plain :
    Computes r u (fun x => encode ((A) x).state
      (V19ResponderProofRoute.reply (C := D x) S (n x) R (z x) (t x) (e x))) := by
  apply routed (D := D) (g := g) (e := e) (z := z) hf C W h N T Z E
  · have M := (V19ResponderProofCodec.unpack (a := A) (e := e) h E).1
    exact V19TargetProofDispatch.reply hf C W (D := D) (e := e) (z := z) h N T Z M
  · exact fun _ _ eq => V19TargetProofDispatch.reply_data eq

variable (U : Computes r u (digits slots)) (B : Computes r u (digits fun x => (c x).val))
include U B

theorem earlierCode (J : Computes r u (digits j)) :
    Computes r u (fun x => encode ((A) x).state
      (earlier (C := D x) S (n x) R (V19ScheduledRecorder.choose I f (n x))
        (componentActive S (n x) (c x)) (z x) (j x) (t x) (some (e x)))) := by
  apply routed (D := D) (g := g) (e := e) (z := z) hf C W h N T Z E
  · obtain ⟨M,_,L⟩ := V19ResponderProofCodec.unpack (a := A) (e := e) h E
    exact V19TargetProofDispatch.earlier hf C W (D := D) (e := e) (z := z) (c := c)
      h N T Z M U L J B
  · exact fun _ _ eq => V19TargetProofDispatch.earlier_data eq

theorem arrivalCode (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => encode ((A) x).state
      (arriving (C := D x) S (n x) R (V19ScheduledRecorder.choose I f (n x))
        (componentActive S (n x) (c x)) (z x) (i x) (t x) (some (e x)))) := by
  apply routed (D := D) (g := g) (e := e) (z := z) hf C W h N T Z E
  · obtain ⟨M,_,L⟩ := V19ResponderProofCodec.unpack (a := A) (e := e) h E
    exact V19TargetProofDispatch.arriving hf C W (D := D) (e := e) (z := z) (c := c) (i := i)
      h N T Z M U L J B
  · exact fun _ _ eq => V19TargetProofDispatch.arriving_data eq


end
end OwfCommit.V19ResponderProofDispatch

