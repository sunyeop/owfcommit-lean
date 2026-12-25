import V19GuessProofStep
import V19GuessProofSize
import V19ResponderProofLoop

/-! Uniform replay of any contiguous public receiver interval by a finite classical controller. -/
namespace OwfCommit.V19GuessProofSpan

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
set_option maxHeartbeats 230000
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

open V19GuessProofSize (increment sizeOfPlace)
open V19ResponderProofLoop (Iterate loop atTick)
open V19FlowProofPlan (Plan)

theorem loop_eq (P : BitProtocol) (A : Program) (n k : ℕ) (live : Transcript → Bool)
    (z : Bits (P.receiverCoins n)) (j : ℕ) (a : Place) (len : ℕ) :
    span P A n k live z j a len =
      loop a 1 (fun i => step P A n k live z (j+i)) len := by
  induction len with
  | zero => rfl
  | succ l ih => rw [span,loop,ih,Nat.mul_one]

variable {X : Type} {r n k j : X → ℕ} {u c m : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "S₀" => V19Grid.schedule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "R₀" => V19Abort.rule I.wire f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {z : ∀ x, Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n x))}


open V19RoutineProofRelease
open V19StackProofCode V19StackProofUnary V19StackProofCompose

theorem widths {a : ℕ → ℕ} (H : WidthCode a) : Poly id a := by
  have input : Fits id (digits id) := fit.mpr (self _)
  exact size input (V19RoutineProofWidth.invoke H input (identity _ _))

include C W in
theorem replies (N : Poly r n) : Poly r (fun x => V19HonestReplyWidth.bound I.wire d (n x)) := by
  have q : Poly id (V19HonestReplyWidth.bound I.wire d) :=
    V19HonestReplyWidth.polynomial_index I (widths C.indexWidth) (widths C.inputWidth) (widths W)
  exact (q.restrict n).raise N

include C W in
theorem budget (N : Poly r n) : Poly r (fun x => increment I d A (n x)) :=
  ((const _ 16).add ((const _ 5).mul (N.fuel (V19UniformSender.observer A)))).add
    ((const _ 4).mul (replies C W N))

include hf C W in
theorem serves {v : X → Place} {l : X → ℕ} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j)) (L : Computes r u (digits l))
    (Z : Computes r u (fun x => List.ofFn (z x))) (V : Computes r u (fun x => place (v x))) :
    Serves r u (fun x => span P₀ A (n x) (k x) ((R₀).valid (n x)) (z x) (j x) (v x) (l x))
      l (fun _ => place) := by
  let cmd := fun x i => step P₀ A (n x) (k x) ((R₀).valid (n x)) (z x) (j x + i)
  have B := budget C W A (size input N)
  have iter : Iterate r u v l (fun _ => 1) cmd (fun _ => place) := by
    refine ⟨L,K,number input 1,V,?_,?_⟩
    · have seed := size input (V19HonestProofBits.len input V)
      refine ⟨_,seed.add ((size input L).mul B),?_⟩
      intro x m h lt _
      unfold atTick cmd
      rw [← loop_eq]
      exact (V19GuessProofSize.many I f A (n x) (k x) (z x) (j x) (v x) m _).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ lt.le) _)
    · intro Y s w a m y H _ M Yc
      exact V19GuessProofStep.serves hf C W A (z := fun i => z (a i)) (v := y) H.fit
        (H.get N) (H.get K) (plus H.fit (H.get J) M) (H.get Z) Yc
  exact V19ResponderProofOption.replace (V19ResponderProofLoop.serves iter)
    (fun x => loop_eq ..) (fun x => (Nat.mul_one _).symm)

end
end OwfCommit.V19GuessProofSpan
