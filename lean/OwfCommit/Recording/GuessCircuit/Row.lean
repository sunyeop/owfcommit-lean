import OwfCommit.Recording.GuessCircuit.Branch
import OwfCommit.Recording.GuessCircuit.Terminal

/-! A uniform five-step terminal controller for both signs and both measurement choices. -/
namespace OwfCommit.GuessCircuitRow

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
set_option maxHeartbeats 220000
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
open GuessCircuitFrame (place placeData format parse unpack report reportData sent)
open WordAlgorithmRelease
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerCompose (thenDo)
open SenderMemoryScript (Row Static first)
open MeasuredProgramLocal (action)
open GuessCircuitBody (Body Built)
open GuessCircuitBranch (bool unit follow verify detect phase either route)
open GuessCircuitBody (test run)
open GuessCircuitRead (result)
open GuessCircuitTerminal (terminal)
open SenderCircuitPlan (prepare read)

variable {X : Type} {r n k : X → ℕ} {u c : X → Word} {t : X → Transcript}
    (A : Program) {D : ∀ x, Body (width A (n x))} {negate measure : X → Bool}

theorem firstSlot (input : Fits r u) (N : Computes r u (digits n))
    (T : History r u t) (U : Computes r u c) :
    Serves r u (fun x => prepare A (n x) (k x) (t x) (c x))
      (fun _ => 1) (fun _ => unit) where
  command _ _ H _ _ := H.get (SenderCircuitCode.prepare A input N T U).2.1
  output _ _ H _ _ := literal H.fit []

theorem readSlot (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (T : History r u t) (U : Computes r u c) :
    Serves r u (fun x => read A (n x) (k x) (t x) (c x))
      (fun _ => 1) (fun _ => bool) where
  command _ h H W _ :=
    (SenderCircuitUniform.read A h H.fit (H.get N) (H.get K) (H.get T) (H.get U) W.data).1
  output _ h H W _ :=
    (SenderCircuitUniform.read A h H.fit (H.get N) (H.get K) (H.get T) (H.get U) W.data).2

theorem serves (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (T : History r u t) (U : Computes r u c) (B : Built r u D)
    (G : Bit r u negate) (M : Bit r u measure) :
    Serves r u (fun x => terminal A (n x) (k x) (t x) (c x) (D x) (negate x) (measure x))
      (fun _ => 5) (fun _ => bool) := by
  have R := route G (readSlot A N K T U)
  have idle : Serves r u (fun x => (constant false : Plan Bool (memory A (n x)) (k x)))
      (fun _ => 1) (fun _ => bool) := fixed (literal input [false])
  have pick := either M (detect K B.selected) idle
  have last := follow K (number input 1) pick R
  have path := follow K (number input 1) (phase (k := k) B.phase) last
  have check := verify input K (detect K B.verified) path
  exact follow K (number input 1) (firstSlot A input N T U) check

end
end OwfCommit.GuessCircuitRow
