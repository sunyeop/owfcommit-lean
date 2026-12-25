import V19GuessProofBranch
import V19GuessProofTerminal

/-! A uniform five-step terminal controller for both signs and both measurement choices. -/
namespace OwfCommit.V19GuessProofRow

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

variable {X : Type} {r n k : X → ℕ} {u c : X → Word} {t : X → Transcript}
    (A : Program) {D : ∀ x, Body (width A (n x))} {negate measure : X → Bool}

theorem firstSlot (input : Fits r u) (N : Computes r u (digits n))
    (T : History r u t) (U : Computes r u c) :
    Serves r u (fun x => prepare A (n x) (k x) (t x) (c x))
      (fun _ => 1) (fun _ => unit) where
  command _ _ H _ _ := H.get (V19SendProofCode.prepare A input N T U).2.1
  output _ _ H _ _ := literal H.fit []

theorem readSlot (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (T : History r u t) (U : Computes r u c) :
    Serves r u (fun x => read A (n x) (k x) (t x) (c x))
      (fun _ => 1) (fun _ => bool) where
  command _ h H W _ :=
    (V19SendProofUniform.read A h H.fit (H.get N) (H.get K) (H.get T) (H.get U) W.data).1
  output _ h H W _ :=
    (V19SendProofUniform.read A h H.fit (H.get N) (H.get K) (H.get T) (H.get U) W.data).2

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
end OwfCommit.V19GuessProofRow
