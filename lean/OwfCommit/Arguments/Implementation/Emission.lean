import OwfCommit.Arguments.Implementation.Writer
import OwfCommit.Arguments.Implementation.Install

/-! The source table determines the amount of private space for the final operation. The live emitter computes this difference at each length, without any width oracle. -/
namespace OwfCommit.ArgumentImplementationEmission

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open ArgumentImplementationFields ArgumentImplementationQuery
open OpeningLiveSend (graphQuery encode)
open SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded)
open SharedOpening (report observe decodeReport reportFrame)
open WordAlgorithmTotal (output)
open VerifierInputReport (save)
open SenderMachine (memory width)
open GateArithmeticTable (room)
open ArgumentImplementationObserve (request native op gates answer)
open ArgumentImplementationDispatch (Outside marked compile)
open SharedOpeningProgram (guard_run_true guarded_false)
open ArgumentImplementationInstall (Call Tables installWith)
open ArgumentImplementationObserve (logarithm)
open VerifierInputLoad (instructions)
open VerifierInputList (Commands)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

def reserve (H B : Hardware) (n : ℕ) := width B n - width H n

def write {H : Hardware} {L : ℕ → ℕ} (B : Hardware) (a : Call H L) :=
  GateStream.encode (ArgumentImplementationPad.block (op H a.n a.t a.f).1 (reserve H B a.n))

abbrev Compiled (H : Hardware) (L : ℕ → ℕ) (B U : Hardware) :=
  Tables H L B U (write B)

variable {X : Type} {r n : X → ℕ} {u : X → Word} {f : X → Saved} {t : X → Transcript}

theorem nativeSteps (H : Hardware) (input : Fits r u) (N : Computes r u (digits n))
    (Q : Computes r u (fun x => (native H (n x) (t x) (f x)).encode)) :
    Commands r u (fun x => instructions (op H (n x) (t x) (f x)).1) := by
  have D := numEq (VerifierInputSource.source input H N).1
    (g := fun x => Nat.clog 2 (memory H (n x))) (fun _ => (logarithm _ _).symm)
  have W := VerifierInputLoad.describe H input Q N (d := fun x => memory H (n x))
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
  have P := (VerifierInputSource.source input H N).1
  have K := minus input (VerifierInputSource.source input B N).1 P
  have E := (ArgumentImplementationObserve.operation (t := Call.t) (f := Call.f) H input N Q).1
  have V := nativeSteps (t := Call.t) (f := Call.f) H input N Q
  have fields := ArgumentImplementationWriter.widened
    (p := fun a : Call H L => width H a.n) (k := fun a => reserve H B a.n)
    (W := fun a => (op H a.n a.t a.f).1) input P K E V
  exact fields.bytes input

theorem implementation (H B : Hardware) {L : ℕ → ℕ} (size : Poly id L) :
    ∃ U, Compiled H L B U :=
  installWith H L B size (generate H B size)

end OwfCommit.ArgumentImplementationEmission
