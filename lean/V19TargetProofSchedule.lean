import V19HonestProofPrograms
import V19QueryProofBinary
import V19FiniteGateCompiler

/-! Finite-table counters for the two-stage recorder. Both padded counts and the full power-of-two slot count are polynomial for a fixed binding exponent. -/
namespace OwfCommit.V19TargetProofSchedule

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift index source extended)
open V19CircuitProofPacket (cat)
open V19HonestProofBits (dot width)
open TwoPhaseCommitment (splitTape)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19RoutineProofSum (logTwo numEq)
open V19PendingSelection (padded)
open V19HonestProofPrograms (build)
open V19OrderedPublic (publicCount repetitionCount)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

abbrev Num {X : Type} (r : X → ℕ) (u : X → Word) (a : X → ℕ) := Computes r u (digits a)

abbrev BitCode {X : Type} (r : X → ℕ) (u : X → Word) {a : X → ℕ} (v : ∀ x, Bits (a x)) :=
  Computes r u (fun x => List.ofFn (v x))

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : Code I) (W : WidthCode d)

local notation "S" => V19Grid.schedule I.wire f

open private OwfCommit.V19FiniteGateCompiler.exponent from V19FiniteGateCompiler

theorem dyadic {a : X → ℕ} (h : Fits r u) (A : Num r u a) (pos : ∀ x, 0 < a x) :
    Num r u (fun x => padded (a x)) := by
  have cap := (const r 2).mul (size h A)
  exact V19QueryProofBinary.power h (logTwo h A)
    (cap.mono (fun x => ShiftedTargetHash.paddedSize_le_twice (pos x)))

include C W

theorem receiver (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => (S).copies.receiverCoins (n x)) :=
  (build f C W h N).recvCoins

theorem components (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => (S).componentsPred (n x)+1) :=
  plus h (build f C W h N).components (number h 1)

theorem repetitions (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => (S).repetitionsPred (n x)+1) :=
  (build f C W h N).repetitions

theorem paddedCounts (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => publicCount I f (n x)) ∧
    Num r u (fun x => repetitionCount I f (n x)) :=
  ⟨dyadic h (components f C W h N) (fun _ => Nat.succ_pos _),
    dyadic h (repetitions f C W h N) (fun _ => Nat.succ_pos _)⟩

theorem roomFor (k : ℕ) (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => 200 * repetitionCount I f (n x) *
      ((publicCount I f (n x))^2 * (n x+1)^(k+k)) + 1) := by
  obtain ⟨A,B⟩ := paddedCounts f C W h N
  have P := V19RoutineProofMul.power h (plus h N (number h 1)) (k+k)
  exact plus h (times h (times h (number h 200) B)
    (times h (V19RoutineProofMul.power h A 2) P)) (number h 1)

theorem exponent (k : ℕ) (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => OwfCommit.V19FiniteGateCompiler.exponent (I := I) (f := f) (n x) k) :=
  logTwo h (roomFor f C W k h N)

theorem slots (k : ℕ) (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => 2^OwfCommit.V19FiniteGateCompiler.exponent (I := I) (f := f) (n x) k) :=
  dyadic h (roomFor f C W k h N) (fun _ => Nat.succ_pos _)

end
end OwfCommit.V19TargetProofSchedule
