import V19GuessProofSafe
import V19GuessProofRow
import V19GuessProofLink
import V19GuessProofAtRoot
import V19CoinProofRoot

/-! Uniformly generated continuation from a reported mask, with optional measurement and sign. -/
namespace OwfCommit.V19GuessProofReplay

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
set_option maxHeartbeats 220000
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
open V19RoutineProofRelease
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofCompose (thenDo)
open V19EndProofScript (Row Static first)
open V19FlowProofLocal (action)
open V19GuessProofBody (Body Built)
open V19GuessProofBranch (bool unit follow verify detect phase either route)
open V19GuessProofBody (test run)
open V19GuessProofRead (result)
open V19GuessProofTerminal (terminal)
open V19SendProofPlan (prepare read)
open V19GuessProofSize (sizeOfPlace)
open V19GuessProofBody (cost Clean)
open V19GuessProofTerminal (Good)
open V19RoutineProofGrowth
open V19StackProofCompose
open V19GuessProofBank (Outputs Bank)
open V19GuessProofRoot (remaining path Safe)
open V19GuessProofSize (sizeOfRecord increment launch many)
open V19GuessProofDomain (Lands)
open V19GuessProofSafe (cap)
open V19GuessProofRoot (trial last)
open V19GuessProofLink (link peel)
open V19RoutineProofMul (times)
open V19GuessProofAtRoot (plan count)
open V19PreKeyExecution (boundary)

variable {X : Type} {r n k l : X → ℕ} {u m c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (A : Program) {D : Outputs A n}
    {b : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {z : ∀ x, Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n x))}

local notation "S₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f

local notation "P₀" => V19PublicTheorem.protocol I.wire f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) {negate measure : X → Bool}

include C W in
theorem clocks (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => boundary S₀ (n x) (i x)) ∧
    Computes r u (digits fun x => remaining S₀ R₀ (n x) (i x)) := by
  have D := V19HonestProofPrograms.build f C W input N
  have P := plus input (times input J D.span) D.first
  exact ⟨P,minus input D.total (plus input P (number input 1))⟩

variable (B : Bank I f A n b r u l k D)
    (bound : ∀ x, cap I d A (n x) (remaining (V19Grid.schedule I.wire f)
      (V19Abort.rule I.wire f) (n x) (i x)) (t x) (m x) (c x) ≤ l x)

include hf C W B bound in
theorem serveTape (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c)
    (G : Bit r u negate) (H : Bit r u measure) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Serves r u (fun x => trial S₀ R₀ A (n x) (k x) (negate x) (i x) (D x)
      (z x) (t x) (m x) (c x) (measure x))
      (fun x => remaining S₀ R₀ (n x) (i x) + 5) (fun _ => bool) := by
  obtain ⟨start,L⟩ := clocks (i := i) C W input N J
  let v := fun x => V19GuessProofRoot.start S₀ R₀ (n x) (z x) (t x) (m x) (c x)
  have X₀ := V19GuessProofStep.start hf C W (z := z) input N Z T M U
  have P := V19GuessProofSpan.serves hf C W A (v := v) (z := z) input N B.width
    (plus input start (number input 1)) L Z X₀
  let Q := fun x => last A (n x) (k x) (negate x) (D x) (measure x)
  have F : Serves r u (fun x => Q x none) (fun _ => 5) (fun _ => bool) :=
    fixed (v := fun _ => false) (literal input [false])
  refine link Q (a := placeData) P B.width L F ?_
  intro Y s w a y R Y₀ V
  obtain ⟨E,C'⟩ := parse (p := y) R.fit Y₀
  have good := B.codes a (fun i => (y i).1) (fun i => (y i).2) R E C'
    (fun i => V19GuessProofSafe.lands A bound (a i) (z (a i)) _ _ (V i))
  exact V19GuessProofRow.serves A R.fit (R.get N) (R.get B.width) E C' good (R.get G) (R.get H)

variable {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}

include hf C W B bound in
theorem serves {y : ∀ x, Bits (V19CoinProofRoot.width I f (n x) (normal x) (i x)+1)}
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c)
    (G : Bit r u negate) (Y : Computes r u (fun x => List.ofFn (y x))) :
    Serves r u (fun x => plan I f A (n x) (k x) R₀ (negate x) (i x) (D x) (t x) (m x) (c x)
      (V19CoinProofRoot.tape I f (n x) (normal x) (i x)) (y x))
      (fun x => count I f (n x) R₀ (i x)) (fun _ => bool) := by
  obtain ⟨H,Z⟩ := peel (z := y) input Y
  have coin := V19CoinProofRoot.emit (f := f) (normal := normal) (i := i)
    (z := fun x => Fin.tail (y x)) C W input N J Z
  let tape := fun x => V19CoinProofRoot.tape I f (n x) (normal x) (i x) (Fin.tail (y x))
  exact route H (serveTape A (i := i) (z := tape) hf C W B bound input N J T M U G H coin)

end
end OwfCommit.V19GuessProofReplay
