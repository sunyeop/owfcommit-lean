import V19ResponderProofTrial
import V19RoundProofBinary
import V19HashProofRows

/-! Read an arbitrary block with a finite selector, including zero copies and padded indices. -/
namespace OwfCommit.V19ResponderProofSelect

open Filter NativeTargetHash
open V19PublicKey (Index)
open V19FairTapeMachine (Code append WidthCode)
open V19UniformInverter (backend)
open V19LengthProofRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19ResponderProofTrial
open V19RoutineProofPredicate (natLt branch)
open V19RankProofDivide (value value_vector)
open PermutationDecoder (binary)
open ShiftedTargetHash (paddedSize paddedSize_le_twice)
open V19RoutineProofSum (numEq)

variable {X : Type} {r n d m i : X → ℕ} {u : X → Word}

theorem rank_le (c : ℕ) (t : Bits (Nat.clog 2 c)) : (binary _ t).val ≤ 2*c := by
  have h : (binary _ t).val < paddedSize c := (binary _ t).isLt
  by_cases pos : 0 < c
  · exact h.le.trans (paddedSize_le_twice pos)
  · have zero : c = 0 := Nat.eq_zero_of_not_pos pos
    have one : paddedSize c = 1 := by simp [zero,paddedSize]
    omega

theorem rank {t : ∀ x, Bits (Nat.clog 2 (m x))} (fit : Fits r u)
    (M : Computes r u (digits m)) (T : Computes r u (fun x => List.ofFn (t x))) :
    Computes r u (digits fun x => (binary _ (t x)).val) := by
  have small : Poly r (fun x => value (List.ofFn (t x))) := by
    apply ((const r 2).mul (size fit M)).mono
    intro x
    rw [value_vector]
    exact rank_le _ _
  exact numEq (V19RoundProofBinary.decode fit T small) (fun _ => value_vector _)

theorem readBlock {v : ∀ x, Bits (m x * d x)} (fit : Fits r u)
    (M : Computes r u (digits m)) (D : Computes r u (digits d)) (S : Computes r u (digits i))
    (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => List.ofFn (block (m := m x) (i x) (v x))) := by
  apply branch fit (natLt fit S M)
  · let p := fun x : {x // i x < m x} => x.val
    have row := V19HashProofRows.nth (v := fun x => v (p x))
      (i := fun x => ⟨i (p x),x.property⟩) (fit.restrict p) (V.restrict p) (S.restrict p) (D.restrict p)
    apply row.output
    intro x
    simp [block,p,x.property]
  · let p := fun x : {x // ¬i x < m x} => x.val
    apply (uniformBits (fit.restrict p) (D.restrict p) false).output
    intro x
    simp [block,p,x.property,List.ofFn_const]

end
end OwfCommit.V19ResponderProofSelect
