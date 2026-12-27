import OwfCommit.Recording.GuessCircuit.Capture
import OwfCommit.Recording.GuessCircuit.Envelope
import OwfCommit.Recording.GuessCircuit.Replay
import OwfCommit.Recording.GuessCircuit.Source

/-! Generate a source-to-mask path and subsequently the fresh independent root continuation. -/
namespace OwfCommit.GuessCircuitResume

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
open PreKeyExecution (boundary)
open GuessCircuitSource (Valid tail plan count)
open GuessCircuitEnvelope (entry)
open GuessCircuitMask (Mask len)
open GuessCircuitFrame (packet packetData)

variable {X : Type} {r n k l : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (A : Program) {D : Outputs A n}
    {b : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {z : ∀ x, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n x))}

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f

local notation "P₀" => PublicTheorem.protocol I.wire f

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) {negate : X → Bool}

variable {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
    (B : Bank I f A n b r u l k D)
    (bound : ∀ x, entry I d A (n x) (len I f (n x) (normal x) (i x))
      (remaining (ProtocolGrid.schedule I.wire f) (ExchangeGrammar.rule I.wire f) (n x) (i x))
      (t x) (c x) ≤ l x)

include B bound in
theorem valid (input : Fits r u) (x : X) :
    Valid I f A (n x) (k x) (normal x) (b x) (i x) (D x) (t x) (c x) := by
  refine ⟨B.room x,?_⟩
  intro r u m w H y
  have e := (GuessCircuitEnvelope.bound I f A (n x) (k x) (normal x) (i x) (t x) (c x) r H).trans
    (bound x)
  let p := fun _ : Unit => x
  have bnk := GuessCircuitSafe.pull A B ((Access.same input).restrict p)
  exact GuessCircuitSafe.safe A (i := fun _ : Unit => i x) (t := fun _ => u)
    (m := fun _ => m) (c := fun _ => w) bnk (fun _ => e) () _

include hf C W B bound in
theorem serveTape {y : ∀ x, Bits (SourceCoinsRoot.width I f (n x) (normal x) (i x)+1)}
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (T : History r u t)
    (U : Computes r u c) (G : Bit r u negate) (Z : Computes r u (fun x => List.ofFn (z x)))
    (Y : Computes r u (fun x => List.ofFn (y x))) :
    Serves r u (fun x => GuessCircuitSource.fixed I f A (n x) (k x) (normal x) (i x) (negate x)
      (D x) (t x) (c x) (z x) (y x)) (fun x => count I f (n x) (normal x) (i x)) (fun _ => bool) := by
  have L := (GuessCircuitCapture.clocks (f := f) (i := i) (normal := normal) C W input N J).2.2
  have P := GuessCircuitCapture.serves A (i := i) (normal := normal) (z := z)
    hf C W input N B.width J T U Z
  let Q := fun x a => tail I f A (n x) (k x) (normal x) (i x) (negate x) (D x) a (y x)
  have F : Serves r u (fun x => Q x none) (fun x => GuessCircuitAtRoot.count I f (n x) R₀ (i x))
      (fun _ => bool) :=
    ResponseSamplerCompose.fixed (v := fun x => y x 0) (peel (z := y) input Y).1
  refine link Q (a := packetData) P B.width (plus input L (number input 1)) F ?_
  intro Y' s w a o R E V
  obtain ⟨H,D₀⟩ := project (v := fun j => record (o j).1)
    (w := fun j => reportData (o j).2) R.fit E
  obtain ⟨M,C'⟩ := unpack (p := fun j => (o j).2) R.fit D₀
  refine GuessCircuitReplay.serves A (normal := fun j => normal (a j)) (i := fun j => i (a j))
    (t := fun j => (o j).1) (m := fun j => (o j).2.1) (c := fun j => (o j).2.2)
    (y := fun j => y (a j)) hf C W (GuessCircuitSafe.pull A B R) ?_
    R.fit (R.get N) (R.get J) H M C' (R.get G) (R.get Y)
  intro j
  exact (GuessCircuitEnvelope.bound I f A (n (a j)) (k (a j)) (normal (a j)) (i (a j))
    (t (a j)) (c (a j)) (z (a j)) (V j)).trans (bound (a j))

theorem partition {e v : X → ℕ} {q : ∀ x, Bits (e x + v x)}
    (input : Fits r u) (E : Computes r u (digits e))
    (Q : Computes r u (fun x => List.ofFn (q x))) :
    Computes r u (fun x => List.ofFn ((Fin.appendEquiv (e x) (v x)).symm (q x)).1) ∧
    Computes r u (fun x => List.ofFn ((Fin.appendEquiv (e x) (v x)).symm (q x)).2) := by
  let a := fun x => ((Fin.appendEquiv (e x) (v x)).symm (q x)).1
  let b := fun x => ((Fin.appendEquiv (e x) (v x)).symm (q x)).2
  have eq (x : X) : List.ofFn (q x) = List.ofFn (a x) ++ List.ofFn (b x) := by
    rw [← List.ofFn_fin_append]
    exact congrArg List.ofFn ((Fin.appendEquiv (e x) (v x)).apply_symm_apply (q x)).symm
  constructor
  · apply (take input Q E).output
    intro x
    rw [eq]
    simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn (a x)) (l₂ := List.ofFn (b x))
  · apply (drop input Q E).output
    intro x
    rw [eq]
    simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn (a x)) (l₂ := List.ofFn (b x))

include hf C W B bound in
theorem serves {q : ∀ x, Bits (SourceCoinsSource.width I f (n x) (normal x) (i x) +
      (SourceCoinsRoot.width I f (n x) (normal x) (i x)+1))}
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (T : History r u t)
    (U : Computes r u c) (G : Bit r u negate) (Q : Computes r u (fun x => List.ofFn (q x))) :
    Serves r u (fun x => plan I f A (n x) (k x) (normal x) (i x) (negate x) (D x)
      (t x) (c x) (q x)) (fun x => count I f (n x) (normal x) (i x)) (fun _ => bool) := by
  have E := SourceCoinsSource.size (f := f) (normal := normal) (i := i) C W input N J
  let split := fun x => (Fin.appendEquiv (SourceCoinsSource.width I f (n x) (normal x) (i x))
    (SourceCoinsRoot.width I f (n x) (normal x) (i x)+1)).symm (q x)
  obtain ⟨Z,Y⟩ := partition (q := q) input E Q
  have H := SourceCoinsSource.emit (f := f) (normal := normal) (i := i)
    (z := fun x => (split x).1) C W input N J Z
  exact serveTape A (normal := normal) (i := i) (y := fun x => (split x).2)
    (z := fun x => SourceCoinsSource.tape I f (n x) (normal x) (i x) (split x).1)
    hf C W B bound input N J T U G H Y

end
end OwfCommit.GuessCircuitResume
