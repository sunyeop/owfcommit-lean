import OwfCommit.Recording.ResponseSampler.Trial
import OwfCommit.Simulation.RoundInput.Binary
import OwfCommit.Hashing.IndexedCircuit.Rows

/-! Read an arbitrary block with a finite selector, including zero copies and padded indices. -/
namespace OwfCommit.ResponseSamplerSelect

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open ResponseSamplerTrial
open WordAlgorithmPredicate (natLt branch)
open PermutationIndexDivide (value value_vector)
open PermutationDecoder (binary)
open ShiftedTargetHash (paddedSize paddedSize_le_twice)
open WordAlgorithmSum (numEq)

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
  exact numEq (RoundInputCodeBinary.decode fit T small) (fun _ => value_vector _)

theorem readBlock {v : ∀ x, Bits (m x * d x)} (fit : Fits r u)
    (M : Computes r u (digits m)) (D : Computes r u (digits d)) (S : Computes r u (digits i))
    (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => List.ofFn (block (m := m x) (i x) (v x))) := by
  apply branch fit (natLt fit S M)
  · let p := fun x : {x // i x < m x} => x.val
    have row := IndexedHashCircuitRows.nth (v := fun x => v (p x))
      (i := fun x => ⟨i (p x),x.property⟩) (fit.restrict p) (V.restrict p) (S.restrict p) (D.restrict p)
    apply row.output
    intro x
    simp [block,p,x.property]
  · let p := fun x : {x // ¬i x < m x} => x.val
    apply (uniformBits (fit.restrict p) (D.restrict p) false).output
    intro x
    simp [block,p,x.property,List.ofFn_const]

end
end OwfCommit.ResponseSamplerSelect
