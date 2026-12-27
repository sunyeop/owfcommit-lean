import OwfCommit.Recording.GuessCircuit.Mask
import OwfCommit.Recording.GuessCircuit.Span
import OwfCommit.Recording.ResponseSampler.Chain
import OwfCommit.Extraction.ReceiverCoins.Widths

/-! Generate the source interval and the optional mask reported at its endpoint. -/
namespace OwfCommit.GuessCircuitCapture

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
set_option maxHeartbeats 245000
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
open WordAlgorithmMul (times)
open WordAlgorithmLoop (septenary)
open WordAlgorithmSum (numEq logTwo)
open HonestImplementationCompute (bound7 out)
open SourceGuessEffect (sourceClock maskClock)
open GuessCircuitMask (Mask len capture path segment)
open GuessCircuitFrame (packet packetData)
open WordAlgorithmRelease
open ResponseSamplerChain (chain)

variable {X : Type} {r n k : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}

local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "P₀" => PublicTheorem.protocol I.wire f

theorem clocks (C : Code I) (W : WidthCode d) (input : Fits r u)
    (N : Computes r u (digits n)) (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => sourceClock I f (n x) (normal x) (i x)) ∧
    Computes r u (digits fun x => maskClock I f (n x) (i x)) ∧
    Computes r u (digits fun x => len I f (n x) (normal x) (i x)) := by
  have D := WordAlgorithmWidth.invoke W input N
  have F := HonestImplementationPrograms.build f C W input N
  have L := plus input F.root (number input 1)
  have p := septenary input (logTwo input N) (bound7 input N)
  have Y := HonestImplementationMeasure.exchanges input (maximum input N D) (out input N (number input 0))
  have H := numEq (times input (times input L p) Y) (fun x =>
    (SourceCompletion.sourceRounds_eq I.wire f (n x) (normal x) (i x)).symm)
  have B := times input J F.span
  have S := plus input B H
  have M := plus input B F.first
  exact ⟨S,M,minus input M S⟩

variable (A : Program)

theorem collect {a : X → Transcript × Message} (input : Fits r u)
    (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (J : Computes r u (digits fun x => maskClock I f (n x) (i x)))
    (Q : Computes r u (fun x => placeData (a x))) :
    Serves r u (fun x => capture I f A (n x) (k x) (i x) (some (a x)))
      (fun _ => 1) (fun _ => packet) := by
  obtain ⟨T,U⟩ := parse (p := a) input Q
  have B := sent A input N K J T U
  refine ResponseSamplerChain.lift (a := fun _ => reportData) (b := fun _ => packetData)
    (fun x p => ((a x).1,p)) input B ?_
  intro Y s v p o H D
  exact cat H.fit (wrap H.fit (H.get T)) D

theorem serves {z : ∀ x, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n x))}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)
    (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Serves r u (fun x => path I f A (n x) (k x) R₀ (normal x) (i x) (z x) (t x) (c x))
      (fun x => len I f (n x) (normal x) (i x)+1) (fun _ => packet) := by
  obtain ⟨S,M,L⟩ := clocks (f := f) (i := i) (normal := normal) C W input N J
  have V := cat input (literal input [true]) (format input T U)
  have P := GuessCircuitSpan.serves hf C W A (v := fun x => some (t x,c x)) (z := z)
    input N K S L Z V
  refine chain (a := fun _ => placeData) (m := fun _ => 1)
    (fun x => capture I f A (n x) (k x) (i x)) P K L ?_ ?_
  · exact ResponseSamplerOption.failed (f := fun _ => packetData) input
  · intro Y s v p o H D
    exact collect (f := f) (i := fun y => i (p y)) A (a := o) H.fit (H.get N) (H.get K) (H.get M) D

end
end OwfCommit.GuessCircuitCapture
