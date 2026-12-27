import OwfCommit.Protocol.HonestImplementation.Programs
import OwfCommit.Simulation.QueryCompiler.Binary
import OwfCommit.Circuits.Gates.FiniteGateCompiler

/-! Finite-table counters for the two-stage recorder. Both padded counts and the full power-of-two slot count are polynomial for a fixed binding exponent. -/
namespace OwfCommit.TargetReductionSchedule

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift index source extended)
open GateArithmeticPacket (cat)
open HonestImplementationBits (dot width)
open TwoPhaseCommitment (splitTape)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open WordAlgorithmSum (logTwo numEq)
open PendingSelection (padded)
open HonestImplementationPrograms (build)
open OrderedPublic (publicCount repetitionCount)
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

local notation "S" => ProtocolGrid.schedule I.wire f

open private OwfCommit.FiniteGateCompiler.exponent from OwfCommit.Circuits.Gates.FiniteGateCompiler

theorem dyadic {a : X → ℕ} (h : Fits r u) (A : Num r u a) (pos : ∀ x, 0 < a x) :
    Num r u (fun x => padded (a x)) := by
  have cap := (const r 2).mul (size h A)
  exact VerifierQueryBinary.power h (logTwo h A)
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
  have P := WordAlgorithmMul.power h (plus h N (number h 1)) (k+k)
  exact plus h (times h (times h (number h 200) B)
    (times h (WordAlgorithmMul.power h A 2) P)) (number h 1)

theorem exponent (k : ℕ) (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) (n x) k) :=
  logTwo h (roomFor f C W k h N)

theorem slots (k : ℕ) (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => 2^OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) (n x) k) :=
  dyadic h (roomFor f C W k h N) (fun _ => Nat.succ_pos _)

end
end OwfCommit.TargetReductionSchedule
