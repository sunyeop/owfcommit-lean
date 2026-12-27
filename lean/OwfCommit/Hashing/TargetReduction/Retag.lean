import OwfCommit.Hashing.TargetReduction.Decision

/-! Changing the width index by a proof of equality leaves the branch selector and the encoded table unchanged. A selected cell supplies both its success flag and its zero-defaulted string. -/
namespace OwfCommit.TargetReductionRetag

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open TargetReductionSchedule (Num BitCode)
open WordAlgorithmJoin WordAlgorithmSlice
open PreKeyRecorder (choose)
open RecorderControllerCodec (Table encode cell)
open WordAlgorithmArray (front)
open WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose WordAlgorithmPair WordAlgorithmRelease WordAlgorithmFlush
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {a b c v : ℕ}

theorem choose_eq (I : Index F) (f : FunctionFamily d) (n : ℕ) (hw : a = b) :
    (fun i t m (L : Table ((ProtocolGrid.schedule I.wire f).copies.count n) a (F.width n)) =>
      choose I f n i t m (fun i (j : Fin b) => L i (Fin.cast hw.symm j))) =
    choose (W := a) I f n := by
  subst b
  rfl

theorem encode_eq (hw : a = b) (L : Table c a v) :
    encode (fun i (j : Fin b) => L i (Fin.cast hw.symm j)) = encode L := by
  subst b
  rfl

variable {X : Type} {r n p q m : X → ℕ} {u : X → Word}

theorem payload {y : ∀ x, Option (Bits (m x))} (h : Fits r u)
    (K : BitCode r u (fun x => cell (y x))) :
    Bit r u (fun x => (y x).isSome) ∧
    BitCode r u (fun x => (y x).getD (fun _ => false)) := by
  constructor
  · apply (front h K).output
    intro x
    cases e : y x <;> simp [cell,List.ofFn_succ,WordAlgorithmArray.first,e]
  · apply (drop h K (number h 1)).output
    intro x
    cases e : y x <;> simp [cell,List.ofFn_succ,e]

theorem read {L : ∀ x, Table (n x) (p x) (m x)}
    {i : ∀ x, Fin (n x)} {j : ∀ x, Fin (q x)}
    (hw : ∀ x, p x = q x) (h : Fits r u) (P : Num r u p) (B : Num r u m)
    (E : Computes r u (fun x => encode (L x))) (I : Num r u (fun x => (i x).val))
    (J : Num r u (fun x => (j x).val)) :
    let y := fun x => L x (i x) (Fin.cast (hw x).symm (j x))
    Bit r u (fun x => (y x).isSome) ∧
    BitCode r u (fun x => (y x).getD (fun _ => false)) :=
  payload h (RecorderControllerCodec.read (t := L) (i := i)
    (j := fun x => Fin.cast (hw x).symm (j x)) h P B E I J)

end
end OwfCommit.TargetReductionRetag
