import OwfCommit.Recording.GuessCircuit.Safe
import OwfCommit.Recording.GuessCircuit.Row
import OwfCommit.Recording.GuessCircuit.Link
import OwfCommit.Recording.GuessCircuit.AtRoot
import OwfCommit.Extraction.ReceiverCoins.Root

/-! Uniformly generated continuation from a reported mask, with optional measurement and sign. -/
namespace OwfCommit.GuessCircuitReplay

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
open GuessCircuitSize (sizeOfPlace)
open GuessCircuitBody (cost Clean)
open GuessCircuitTerminal (Good)
open WordAlgorithmGrowth
open StackProgramCompose
open GuessCircuitBank (Outputs Bank)
open GuessCircuitRoot (remaining path Safe)
open GuessCircuitSize (sizeOfRecord increment launch many)
open GuessCircuitDomain (Lands)
open GuessCircuitSafe (cap)
open GuessCircuitRoot (trial last)
open GuessCircuitLink (link peel)
open WordAlgorithmMul (times)
open GuessCircuitAtRoot (plan count)
open PreKeyExecution (boundary)

variable {X : Type} {r n k l : X → ℕ} {u m c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (A : Program) {D : Outputs A n}
    {b : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {z : ∀ x, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n x))}

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f

local notation "P₀" => PublicTheorem.protocol I.wire f

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) {negate measure : X → Bool}

include C W in
theorem clocks (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => boundary S₀ (n x) (i x)) ∧
    Computes r u (digits fun x => remaining S₀ R₀ (n x) (i x)) := by
  have D := HonestImplementationPrograms.build f C W input N
  have P := plus input (times input J D.span) D.first
  exact ⟨P,minus input D.total (plus input P (number input 1))⟩

variable (B : Bank I f A n b r u l k D)
    (bound : ∀ x, cap I d A (n x) (remaining (ProtocolGrid.schedule I.wire f)
      (ExchangeGrammar.rule I.wire f) (n x) (i x)) (t x) (m x) (c x) ≤ l x)

include hf C W B bound in
theorem serveTape (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c)
    (G : Bit r u negate) (H : Bit r u measure) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Serves r u (fun x => trial S₀ R₀ A (n x) (k x) (negate x) (i x) (D x)
      (z x) (t x) (m x) (c x) (measure x))
      (fun x => remaining S₀ R₀ (n x) (i x) + 5) (fun _ => bool) := by
  obtain ⟨start,L⟩ := clocks (i := i) C W input N J
  let v := fun x => GuessCircuitRoot.start S₀ R₀ (n x) (z x) (t x) (m x) (c x)
  have X₀ := GuessCircuitStep.start hf C W (z := z) input N Z T M U
  have P := GuessCircuitSpan.serves hf C W A (v := v) (z := z) input N B.width
    (plus input start (number input 1)) L Z X₀
  let Q := fun x => last A (n x) (k x) (negate x) (D x) (measure x)
  have F : Serves r u (fun x => Q x none) (fun _ => 5) (fun _ => bool) :=
    fixed (v := fun _ => false) (literal input [false])
  refine link Q (a := placeData) P B.width L F ?_
  intro Y s w a y R Y₀ V
  obtain ⟨E,C'⟩ := parse (p := y) R.fit Y₀
  have good := B.codes a (fun i => (y i).1) (fun i => (y i).2) R E C'
    (fun i => GuessCircuitSafe.lands A bound (a i) (z (a i)) _ _ (V i))
  exact GuessCircuitRow.serves A R.fit (R.get N) (R.get B.width) E C' good (R.get G) (R.get H)

variable {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}

include hf C W B bound in
theorem serves {y : ∀ x, Bits (SourceCoinsRoot.width I f (n x) (normal x) (i x)+1)}
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c)
    (G : Bit r u negate) (Y : Computes r u (fun x => List.ofFn (y x))) :
    Serves r u (fun x => plan I f A (n x) (k x) R₀ (negate x) (i x) (D x) (t x) (m x) (c x)
      (SourceCoinsRoot.tape I f (n x) (normal x) (i x)) (y x))
      (fun x => count I f (n x) R₀ (i x)) (fun _ => bool) := by
  obtain ⟨H,Z⟩ := peel (z := y) input Y
  have coin := SourceCoinsRoot.emit (f := f) (normal := normal) (i := i)
    (z := fun x => Fin.tail (y x)) C W input N J Z
  let tape := fun x => SourceCoinsRoot.tape I f (n x) (normal x) (i x) (Fin.tail (y x))
  exact route H (serveTape A (i := i) (z := tape) hf C W B bound input N J T M U G H coin)

end
end OwfCommit.GuessCircuitReplay
