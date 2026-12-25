import V19GuessProofMask
import V19GuessProofSpan
import V19ResponderProofChain
import V19CoinProofWidths

/-! Generate the source interval and the optional mask reported at its endpoint. -/
namespace OwfCommit.V19GuessProofCapture

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofBit V19RoutineProofSub
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open V19UniformSender (Program width)
open V19FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 245000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule
open V19ResponderProofOption (encode)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (fixed transform)
open V19RoutineProofScan (project wrap)
open V19RoutineProofTrace (record)
open V19UniformSender (interpreter memory)
open V19GuessProofPrefix (Place step span)
open V19SendProofPlan (send)
open private OwfCommit.V19NativeTrial.destination from V19NativeTrial
open V19CircuitProofPacket (cat)
open V19GuessProofFrame (place placeData format parse unpack report reportData sent)
open V19RoutineProofMul (times)
open V19RoutineProofLoop (septenary)
open V19RoutineProofSum (numEq logTwo)
open V19HonestProofCompute (bound7 out)
open V19SourceGuessEffect (sourceClock maskClock)
open V19GuessProofMask (Mask len capture path segment)
open V19GuessProofFrame (packet packetData)
open V19RoutineProofRelease
open V19ResponderProofChain (chain)

variable {X : Type} {r n k : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}

local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f

theorem clocks (C : Code I) (W : WidthCode d) (input : Fits r u)
    (N : Computes r u (digits n)) (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => sourceClock I f (n x) (normal x) (i x)) ∧
    Computes r u (digits fun x => maskClock I f (n x) (i x)) ∧
    Computes r u (digits fun x => len I f (n x) (normal x) (i x)) := by
  have D := V19RoutineProofWidth.invoke W input N
  have F := V19HonestProofPrograms.build f C W input N
  have L := plus input F.root (number input 1)
  have p := septenary input (logTwo input N) (bound7 input N)
  have Y := V19HonestProofMeasure.exchanges input (maximum input N D) (out input N (number input 0))
  have H := numEq (times input (times input L p) Y) (fun x =>
    (V19SourceClock.sourceRounds_eq I.wire f (n x) (normal x) (i x)).symm)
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
  refine V19ResponderProofChain.lift (a := fun _ => reportData) (b := fun _ => packetData)
    (fun x p => ((a x).1,p)) input B ?_
  intro Y s v p o H D
  exact cat H.fit (wrap H.fit (H.get T)) D

theorem serves {z : ∀ x, Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n x))}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)
    (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Serves r u (fun x => path I f A (n x) (k x) R₀ (normal x) (i x) (z x) (t x) (c x))
      (fun x => len I f (n x) (normal x) (i x)+1) (fun _ => packet) := by
  obtain ⟨S,M,L⟩ := clocks (f := f) (i := i) (normal := normal) C W input N J
  have V := cat input (literal input [true]) (format input T U)
  have P := V19GuessProofSpan.serves hf C W A (v := fun x => some (t x,c x)) (z := z)
    input N K S L Z V
  refine chain (a := fun _ => placeData) (m := fun _ => 1)
    (fun x => capture I f A (n x) (k x) (i x)) P K L ?_ ?_
  · exact V19ResponderProofOption.failed (f := fun _ => packetData) input
  · intro Y s v p o H D
    exact collect (f := f) (i := fun y => i (p y)) A (a := o) H.fit (H.get N) (H.get K) (H.get M) D

end
end OwfCommit.V19GuessProofCapture
