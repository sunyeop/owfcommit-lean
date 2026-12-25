import V19TargetProofSchedule
import V19PadProofInput

/-! Compute the full recorder tape length and recover the three fields and numeric recording slot. Only the exponent of the range is a fixed compilation parameter. -/
namespace OwfCommit.V19TargetProofPacked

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
open V19TargetProofSchedule (components repetitions Num BitCode receiver exponent slots)
open V19PooledInverterSynthesis (Tape)
open V19PadProofInput (pieces)
open PermutationDecoder (binary)
open V19RankProofDivide (value value_vector)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19FiniteGateCompiler.exponent from V19FiniteGateCompiler

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : Code I) (W : WidthCode d)

local notation "S" => V19Grid.schedule I.wire f

variable (k : ℕ)

abbrev total (I : Index F) (f : FunctionFamily d) (k m : ℕ) :=
  V19PooledInverterSynthesis.width I f m +
    ((V19Grid.schedule I.wire f).copies.receiverCoins m +
      OwfCommit.V19FiniteGateCompiler.exponent (I := I) (f := f) m k)

def fields (I : Index F) (f : FunctionFamily d) (k m : ℕ) (t : Bits (total I f k m)) :=
  let p := splitTape (V19PooledInverterSynthesis.width I f m)
    ((V19Grid.schedule I.wire f).copies.receiverCoins m +
      OwfCommit.V19FiniteGateCompiler.exponent (I := I) (f := f) m k) t
  (p.1,splitTape ((V19Grid.schedule I.wire f).copies.receiverCoins m)
    (OwfCommit.V19FiniteGateCompiler.exponent (I := I) (f := f) m k) p.2)

include C W

theorem width (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => V19PooledInverterSynthesis.width I f (n x)) :=
  plus h (logTwo h (components f C W h N)) (logTwo h (repetitions f C W h N))

theorem coins (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => total I f k (n x)) :=
  plus h (width f C W h N) (plus h (receiver f C W h N) (V19TargetProofSchedule.exponent f C W k h N))

theorem slot {t : ∀ x, Bits (OwfCommit.V19FiniteGateCompiler.exponent (I := I) (f := f) (n x) k)}
    (h : Fits r u) (N : Num r u n) (T : BitCode r u t) :
    Num r u (fun x => (binary _ (t x)).val) := by
  have small : Poly r (fun x => value (List.ofFn (t x))) := by
    apply (size h (slots f C W k h N)).mono
    intro x
    rw [value_vector]
    exact (binary _ (t x)).isLt.le
  exact numEq (V19RoundProofBinary.decode h T small) (fun _ => value_vector _)

theorem parse {t : ∀ x, Bits (total I f k (n x))}
    (h : Fits r u) (N : Num r u n) (T : BitCode r u t) :
    let p := fun x => fields I f k (n x) (t x)
    BitCode r u (fun x => (p x).1) ∧ BitCode r u (fun x => (p x).2.1) ∧
    BitCode r u (fun x => (p x).2.2) ∧
    Num r u (fun x => (binary _ (p x).2.2).val) := by
  have A := receiver f C W h N
  have B := V19TargetProofSchedule.exponent f C W k h N
  obtain ⟨P,Q⟩ := pieces (a := fun x => V19PooledInverterSynthesis.width I f (n x))
    (v := t) h (plus h A B) T
  obtain ⟨U,V⟩ := pieces (a := fun x => (S).copies.receiverCoins (n x)) h B Q
  exact ⟨P,U,V,slot f C W k h N V⟩

end
end OwfCommit.V19TargetProofPacked
