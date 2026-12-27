import OwfCommit.Hashing.TargetReduction.Schedule
import OwfCommit.OneWayness.Normalization.Input

/-! Compute the full recorder tape length and recover the three fields and numeric recording slot. Only the exponent of the range is a fixed compilation parameter. -/
namespace OwfCommit.TargetReductionPacked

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
open TargetReductionSchedule (components repetitions Num BitCode receiver exponent slots)
open PooledInverterSynthesis (Tape)
open NormalizationInput (pieces)
open PermutationDecoder (binary)
open PermutationIndexDivide (value value_vector)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.FiniteGateCompiler.exponent from OwfCommit.Circuits.Gates.FiniteGateCompiler

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : Code I) (W : WidthCode d)

local notation "S" => ProtocolGrid.schedule I.wire f

variable (k : ℕ)

abbrev total (I : Index F) (f : FunctionFamily d) (k m : ℕ) :=
  PooledInverterSynthesis.width I f m +
    ((ProtocolGrid.schedule I.wire f).copies.receiverCoins m +
      OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) m k)

def fields (I : Index F) (f : FunctionFamily d) (k m : ℕ) (t : Bits (total I f k m)) :=
  let p := splitTape (PooledInverterSynthesis.width I f m)
    ((ProtocolGrid.schedule I.wire f).copies.receiverCoins m +
      OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) m k) t
  (p.1,splitTape ((ProtocolGrid.schedule I.wire f).copies.receiverCoins m)
    (OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) m k) p.2)

include C W

theorem width (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => PooledInverterSynthesis.width I f (n x)) :=
  plus h (logTwo h (components f C W h N)) (logTwo h (repetitions f C W h N))

theorem coins (h : Fits r u) (N : Num r u n) :
    Num r u (fun x => total I f k (n x)) :=
  plus h (width f C W h N) (plus h (receiver f C W h N) (TargetReductionSchedule.exponent f C W k h N))

theorem slot {t : ∀ x, Bits (OwfCommit.FiniteGateCompiler.exponent (I := I) (f := f) (n x) k)}
    (h : Fits r u) (N : Num r u n) (T : BitCode r u t) :
    Num r u (fun x => (binary _ (t x)).val) := by
  have small : Poly r (fun x => value (List.ofFn (t x))) := by
    apply (size h (slots f C W k h N)).mono
    intro x
    rw [value_vector]
    exact (binary _ (t x)).isLt.le
  exact numEq (RoundInputCodeBinary.decode h T small) (fun _ => value_vector _)

theorem parse {t : ∀ x, Bits (total I f k (n x))}
    (h : Fits r u) (N : Num r u n) (T : BitCode r u t) :
    let p := fun x => fields I f k (n x) (t x)
    BitCode r u (fun x => (p x).1) ∧ BitCode r u (fun x => (p x).2.1) ∧
    BitCode r u (fun x => (p x).2.2) ∧
    Num r u (fun x => (binary _ (p x).2.2).val) := by
  have A := receiver f C W h N
  have B := TargetReductionSchedule.exponent f C W k h N
  obtain ⟨P,Q⟩ := pieces (a := fun x => PooledInverterSynthesis.width I f (n x))
    (v := t) h (plus h A B) T
  obtain ⟨U,V⟩ := pieces (a := fun x => (S).copies.receiverCoins (n x)) h B Q
  exact ⟨P,U,V,slot f C W k h N V⟩

end
end OwfCommit.TargetReductionPacked
