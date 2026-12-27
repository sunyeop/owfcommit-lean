import OwfCommit.Recording.ResponseSampler.Option
import OwfCommit.Recording.ResponseSampler.Driver
import OwfCommit.Machines.WordAlgorithms.History

/-! The residual controller stores the transcript, sender control and recorder projection in separate frames. -/
namespace OwfCommit.ResponseSamplerCodec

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
end OwfCommit.ResponseSamplerCodec
