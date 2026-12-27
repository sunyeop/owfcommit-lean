import OwfCommit.Recording.GuessCircuit.Root
import OwfCommit.Opening.SenderCircuit.Uniform
import OwfCommit.Recording.ResponseSampler.Option
import OwfCommit.Protocol.HonestImplementation.Receiver

/-! A uniform report and a framed encoding of the next transcript and sender control. -/
namespace OwfCommit.GuessCircuitFrame

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmBit WordAlgorithmSub
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open SenderMachine (Program width)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule
open ResponseSamplerOption (encode)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerCompose (fixed transform)
open WordAlgorithmScan (project wrap)
open WordAlgorithmTrace (record)
open SenderMachine (interpreter memory)
open GuessCircuitPrefix (Place step span)
open SenderCircuitPlan (send)
open private OwfCommit.ContinuationTrial.destination from OwfCommit.Binding.ContinuationTrial
open GateArithmeticPacket (cat)

def placeData (p : Transcript × Message) : Word := GraphWire.frame (record p.1) ++ p.2

def place : Place → Word := encode placeData

def reportData (p : Message × Message) : Word := GraphWire.frame p.1 ++ p.2

def report : Option (Message × Message) → Word := encode reportData

def packetData (p : Transcript × Message × Message) : Word :=
  GraphWire.frame (record p.1) ++ reportData p.2

def packet : Option (Transcript × Message × Message) → Word := encode packetData

variable {X : Type} {r n k j : X → ℕ} {u c m : X → Word} {t : X → Transcript}

theorem format (input : Fits r u) (T : History r u t) (U : Computes r u c) :
    Computes r u (fun x => placeData (t x,c x)) :=
  cat input (wrap input T) U

theorem parse {p : X → Transcript × Message} (input : Fits r u)
    (Y : Computes r u (fun x => placeData (p x))) :
    History r u (fun x => (p x).1) ∧ Computes r u (fun x => (p x).2) :=
  project (v := fun x => record (p x).1) input Y

theorem sent (A : Program) (_input : Fits r u)
    (N : Computes r u (digits n)) (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (T : History r u t) (U : Computes r u c) :
    Serves r u (fun x => send A (n x) (k x) (j x) (t x) (c x)) (fun _ => 1) (fun _ => report) where
  command a h p H _ :=
    (SenderCircuitUniform.send A h p.fit (p.get N) (p.get K) (p.get J) (p.get T) (p.get U) H.data).1
  output := by
    intro Y s v a h p H _
    have M := SenderCircuitUniform.send A h p.fit (p.get N) (p.get K) (p.get J)
      (p.get T) (p.get U) H.data
    apply M.2.output
    intro y
    rcases (send A (n (a y)) (k (a y)) (j (a y)) (t (a y)) (c (a y))).output (h y)
      with _ | ⟨m,c⟩ <;> rfl

theorem unpack {p : X → Message × Message} (input : Fits r u)
    (Y : Computes r u (fun x => reportData (p x))) :
    Computes r u (fun x => (p x).1) ∧ Computes r u (fun x => (p x).2) :=
  project (v := fun x => (p x).1) input Y

end
end OwfCommit.GuessCircuitFrame
