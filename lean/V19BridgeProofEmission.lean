import V19BridgeProofWriter
import V19BridgeProofInstall

/-! The source table determines the amount of private space for the final operation. The live emitter computes this difference at each length, without any width oracle. -/
namespace OwfCommit.V19BridgeProofEmission

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19BridgeProofFields V19BridgeProofQuery
open V19OpeningLiveSend (graphQuery encode)
open V19SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded)
open V19SharedOpening (report observe decodeReport reportFrame)
open V19RoutineProofTotal (output)
open V19DecodeProofReport (save)
open V19UniformSender (memory width)
open V19CircuitProofTable (room)
open V19BridgeProofObserve (request native op gates answer)
open V19BridgeProofDispatch (Outside marked compile)
open V19SharedOpeningProgram (guard_run_true guarded_false)
open V19BridgeProofInstall (Call Tables installWith)
open V19BridgeProofObserve (logarithm)
open V19DecodeProofLoad (instructions)
open V19DecodeProofList (Commands)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

def reserve (H B : Hardware) (n : ℕ) := width B n - width H n

def write {H : Hardware} {L : ℕ → ℕ} (B : Hardware) (a : Call H L) :=
  V19GateStream.encode (V19BridgeProofPad.block (op H a.n a.t a.f).1 (reserve H B a.n))

abbrev Compiled (H : Hardware) (L : ℕ → ℕ) (B U : Hardware) :=
  Tables H L B U (write B)

variable {X : Type} {r n : X → ℕ} {u : X → Word} {f : X → Saved} {t : X → Transcript}

theorem nativeSteps (H : Hardware) (input : Fits r u) (N : Computes r u (digits n))
    (Q : Computes r u (fun x => (native H (n x) (t x) (f x)).encode)) :
    Commands r u (fun x => instructions (op H (n x) (t x) (f x)).1) := by
  have D := numEq (V19DecodeProofSource.source input H N).1
    (g := fun x => Nat.clog 2 (memory H (n x))) (fun _ => (logarithm _ _).symm)
  have W := V19DecodeProofLoad.describe H input Q N (d := fun x => memory H (n x))
    (fun _ => by rw [logarithm]) D
  apply W.steps.output
  intro x
  simp only [op,adaptivePhysical]
  cases adaptive H (n x) (memory H (n x)) (native H (n x) (t x) (f x)).encode <;> rfl

theorem generate (H B : Hardware) {L : ℕ → ℕ} (size : Poly id L) :
    Computes (@Call.n H L) Call.bytes (write B) := by
  have input := Call.roomFor (H := H) size
  have raw : Computes (@Call.n H L) Call.bytes (fun a => query a.n (a.j+1) a.t
      (encode a.n (memory H a.n) a.f) ++ []) :=
    (identity _ _).output (fun a => (List.append_nil _).symm)
  obtain ⟨N,T,S,_⟩ := external input raw
  have Q := (separate input S).invoke input T
  have P := (V19DecodeProofSource.source input H N).1
  have K := minus input (V19DecodeProofSource.source input B N).1 P
  have E := (V19BridgeProofObserve.operation (t := Call.t) (f := Call.f) H input N Q).1
  have V := nativeSteps (t := Call.t) (f := Call.f) H input N Q
  have fields := V19BridgeProofWriter.widened
    (p := fun a : Call H L => width H a.n) (k := fun a => reserve H B a.n)
    (W := fun a => (op H a.n a.t a.f).1) input P K E V
  exact fields.bytes input

theorem implementation (H B : Hardware) {L : ℕ → ℕ} (size : Poly id L) :
    ∃ U, Compiled H L B U :=
  installWith H L B size (generate H B size)

end OwfCommit.V19BridgeProofEmission
