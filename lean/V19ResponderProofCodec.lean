import V19ResponderProofOption
import V19ResponderProofDriver
import V19RoutineProofHistory

/-! The residual controller stores the transcript, sender control and recorder projection in separate frames. -/
namespace OwfCommit.V19ResponderProofCodec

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


structure Codec (C : Circuit) (M : Type) where
  control : C.Control → Word
  memory : M → Word

section
variable {C : Circuit} {M : Type} (a : Codec C M)

def Codec.sent (m : Message × C.Control) : Word := frame m.1 ++ a.control m.2
def Codec.fields (p : C.Control × M) : Word := frame (a.control p.1) ++ a.memory p.2
def Codec.out (m : Emitted C M) : Word := frame m.1 ++ a.fields m.2
def Codec.state (y : Record C M) : Word := frame (record y.1) ++ a.fields y.2
def Codec.saved (y : Saved C M) : Word := frame (record y.1) ++ a.out y.2

end

variable {X : Type} {r : X → ℕ} {u : X → Word} {C : X → Circuit} {M : X → Type}
    {a : ∀ x, Codec (C x) (M x)}
    {p : ∀ x, Message × (C x).Control}
    {e : ∀ x, Emitted (C x) (M x)} {y : ∀ x, Record (C x) (M x)} {z : ∀ x, Saved (C x) (M x)}

theorem sent (fit : Fits r u) (D : Computes r u (fun x => (a x).sent (p x))) :
    Computes r u (fun x => (p x).1) ∧ Computes r u (fun x => (a x).control (p x).2) :=
  project fit D

theorem unpack (fit : Fits r u) (D : Computes r u (fun x => (a x).out (e x))) :
    Computes r u (fun x => (e x).1) ∧
    Computes r u (fun x => (a x).control (e x).2.1) ∧
    Computes r u (fun x => (a x).memory (e x).2.2) :=
  ⟨(project fit D).1,project fit (project fit D).2⟩

theorem pack (fit : Fits r u) (D : Computes r u (fun x => (e x).1))
    (B : Computes r u (fun x => (a x).control (e x).2.1))
    (L : Computes r u (fun x => (a x).memory (e x).2.2)) :
    Computes r u (fun x => (a x).out (e x)) :=
  cat fit (wrap fit D) (cat fit (wrap fit B) L)

theorem state (fit : Fits r u) (D : Computes r u (fun x => (a x).state (y x))) :
    History r u (fun x => (y x).1) ∧
    Computes r u (fun x => (a x).control (y x).2.1) ∧
    Computes r u (fun x => (a x).memory (y x).2.2) :=
  ⟨(project fit D).1,project fit (project fit D).2⟩

theorem store (fit : Fits r u) (T : History r u (fun x => (y x).1))
    (B : Computes r u (fun x => (a x).control (y x).2.1))
    (L : Computes r u (fun x => (a x).memory (y x).2.2)) :
    Computes r u (fun x => (a x).state (y x)) :=
  cat fit (wrap fit T) (cat fit (wrap fit B) L)

theorem saved (fit : Fits r u) (D : Computes r u (fun x => (a x).saved (z x))) :
    History r u (fun x => (z x).1) ∧ Computes r u (fun x => (a x).out (z x).2) :=
  project fit D


end
end OwfCommit.V19ResponderProofCodec

